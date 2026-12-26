-- 余类索引和有序时段的对应。角色翻转时，时段的两个余类互换起讫。
import sparse.TicketCoverage
namespace Ticket
open SlideCore SharedGrid Freight MultiMatch Rated RatedLine
variable {k W G i j t x y r l M h K b s R N J P n c : Nat} {q p : Stub}

def phases (R : Nat) := (R*R)*(R*R)
def bursts (R J : Nat) := phases R*J
def quantity (R J W : Nat) := J*2*W*(R*R)

theorem lengths (k R J W : Nat) : seats k R (quantity R J W)=live k W (bursts R J) := by
  unfold seats quantity live bursts phases batch line
  simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

theorem phasePos (pr : 0<R) : 0<phases R := Nat.mul_pos (Nat.mul_pos pr pr) (Nat.mul_pos pr pr)

def sides (R t : Nat) := square (R*R) (t%(phases R))
def first (R t r : Nat) := if r=0 then (sides R t).1 else (sides R t).2
def last (R t r : Nat) := if r=0 then (sides R t).2 else (sides R t).1

theorem side_both (pr : 0<R) (t r : Nat) : first R t r<R*R ∧ last R t r<R*R := by
  have h : inside (R*R) (sides R t) := square_inside (Nat.mod_lt _ (phasePos pr))
  unfold first last
  split
  · exact h
  exact ⟨h.2,h.1⟩

def period (pr : 0<R) (t : Nat) : Season R where
  first := square R (sides R t).1
  last := square R (sides R t).2
  a := square_inside (side_both pr t 0).1
  z := square_inside (side_both pr t 0).2

theorem period_src (pr : 0<R) (t r : Nat) : (period pr t).src r=square R (first R t r) := by
  unfold Season.src first; split <;>rfl
theorem period_dst (pr : 0<R) (t r : Nat) : (period pr t).dst r=square R (last R t r) := by
  unfold Season.dst last; split <;>rfl

def periodId (R x y r : Nat) := if r=0 then block (R*R) x y else block (R*R) y x

theorem period_id (tp : t<phases R) (r : Nat) :
    periodId R (first R t r) (last R t r) r=t := by
  unfold periodId first last
  split <;>simp only [sides,Nat.mod_eq_of_lt tp,square,bmake]

theorem id_period (hx : x<R*R) (hy : y<R*R) (r : Nat) :
    periodId R x y r<phases R ∧
    first R (periodId R x y r) r=x ∧ last R (periodId R x y r) r=y := by
  unfold periodId first last
  split
  · have e : block (R*R) x y<phases R := bgrow hx hy
    exact ⟨e,by simp [sides,Nat.mod_eq_of_lt e,square,bdiv hy],
      by simp [sides,Nat.mod_eq_of_lt e,square,bmod hy]⟩
  have e : block (R*R) y x<phases R := bgrow hy hx
  exact ⟨e,by simp [sides,Nat.mod_eq_of_lt e,square,bmod hx],
    by simp [sides,Nat.mod_eq_of_lt e,square,bdiv hx]⟩

def Stub.slot (q : Stub) (k R J W : Nat) :=
  let serial := block W (block 2 (q.burst%J) q.owner) q.serial
  let outer := block (R*R) serial (last R (q.burst/J) q.owner)
  block (k*k) (block (R*R) outer (first R (q.burst/J) q.owner)) (coord k q.cell)

structure SlotData (q : Stub) (k R J W : Nat) : Prop where
  base : q.valid k W (bursts R J)
  right : 0<R
  blocks : 0<J

theorem SlotData.less (a : SlotData q k R J W) : q.slot k R J W < seats k R (quantity R J W) := by
  have z := a.base
  have s := bgrow (Nat.mod_lt q.burst a.blocks) z.2.1
  have u := side_both a.right (q.burst/J) q.owner
  exact bgrow (bgrow (bgrow (bgrow s z.2.2.1) u.2) u.1) (coord_lt z.2.2.2)

theorem SlotData.reference (a : SlotData q k R J W) (b s : Nat) :
    seatRef k b R s (q.slot k R J W)=terminal b s (label (period a.right) J) q := by
  have h := coord_lt a.base.2.2.2
  have u := side_both a.right (q.burst/J) q.owner
  simp only [seatRef,macroId,minorId,Stub.slot,bmod h,bdiv h,coord_eq a.base.2.2.2,
    bmod u.1,terminal,label,period_src]

#print axioms SlotData.reference
end Ticket
