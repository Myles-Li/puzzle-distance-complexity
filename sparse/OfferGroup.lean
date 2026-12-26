-- 真实票对决定唯一组号，与是否受保护无关。给定组号后，命中等价于两侧静态条件的合取。
import sparse.OfferGuide
namespace Ticket
open SlideCore SharedGrid Freight SharedLine Rated
variable {n N i j M k b R s J W a d r t u x y : Nat} {p q : Stub} {A : Board}

def Stub.home (p : Stub) (R J : Nat) := first R (p.burst/J) p.owner
def Stub.part (p : Stub) (J : Nat) := p.burst%J
def Stub.protected (p : Stub) (W : Nat) := p.serial<W/2
def Stub.request (p q : Stub) (R J : Nat) :=
  block 2 (block J (periodId R (p.home R J) (q.home R J) p.owner) (p.part J)) p.owner

theorem home_inside (pr : 0<R) (p : Stub) (J : Nat) : p.home R J<R*R :=
  (side_both pr _ _).1

theorem request_lt (v : SlotData p k R J W) (q : Stub) :
    p.request q R J<2*(bursts R J) := by
  rw [Nat.mul_comm 2]
  have e := (id_period (home_inside v.right p J) (home_inside v.right q J) p.owner).1
  exact bgrow (bgrow e (Nat.mod_lt _ v.blocks)) v.base.2.1

theorem request_info (v : SlotData p k R J W) (q : Stub) :
    let g := p.request q R J
    g%2=p.owner ∧ g/2%J=p.part J ∧
    first R (g/2/J) (g%2)=p.home R J ∧ last R (g/2/J) (g%2)=q.home R J := by
  have h := v.base.2.1
  have a : p.part J<J := Nat.mod_lt _ v.blocks
  have e := (id_period (home_inside v.right p J) (home_inside v.right q J) p.owner).2
  simp only [Stub.request,bmod h,bdiv h,bmod a,bdiv a,e.1,e.2,and_self]

theorem request_iff (v : SlotData p k R J W) (q : Stub) (z : t<bursts R J) (tr : r<2) :
    p.request q R J=block 2 t r ↔
    p.owner=r ∧ p.part J=t%J ∧ p.home R J=first R (t/J) r ∧
      q.home R J=last R (t/J) r := by
  constructor
  · intro e
    have h := request_info v q
    dsimp only at h
    rw [e,bdiv tr,bmod tr] at h
    exact ⟨h.1.symm,h.2.1.symm,h.2.2.1.symm,h.2.2.2.symm⟩
  rintro ⟨role,part,src,dst⟩
  have bound : t/J<phases R := (Nat.div_lt_iff_lt_mul v.blocks).mpr z
  rw [Stub.request,role,part,src,dst,period_id bound,bmake]

theorem reference_left (v : SlotData p k R J W) (q : Stub) (b s : Nat) :
    Ticket.beacon false b s J (period v.right) (p.request q R J) p.cell =
      terminal b s (label (period v.right) J) p := by
  have h := request_info v q
  simp only [Ticket.beacon,terminal,label,period_src,Bool.false_eq_true,if_false]
  rw [h.2.2.1]
  rfl

theorem reference_right (v : SlotData p k R J W) (q : Stub) (b s : Nat) :
    Ticket.beacon true b s J (period v.right) (p.request q R J) q.cell =
      terminal b s (label (period v.right) J) q := by
  have h := request_info v q
  simp only [Ticket.beacon,terminal,label,if_true]
  rw [((period v.right _).swapped (show p.request q R J%2<2 by omega)).1,
    period_dst,period_src,h.2.2.2]
  rfl

#print axioms request_iff
#print axioms reference_right
end Ticket
