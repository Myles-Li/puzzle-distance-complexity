-- 将每期 Q 个基本轮按累计下取整分为 J 段。长度相差至多一，最后恰好用完所有基本轮。
import sparse.CrossMeeting
import sparse.TicketSlots
namespace Ticket.Fold
open SlideCore SharedGrid Freight MultiMatch
open SharedLine (total total_mono total_change total_reverse total_add total_mul total_const)
variable {k R G Z i j t x y r l M h K b s n P J Q N a u v c d : Nat}
    {T U : Tree M h} {src dst : Perm M} {q p : Stub}


def phases (R : Nat) := R*R
def rounds (R Q : Nat) := phases R*Q
def blocks (R J : Nat) := phases R*J
def quantity (R Q : Nat) := Q*2*R
def quota (k R Q : Nat) := Rated.seats k R (quantity R Q)

theorem lengths (k R Q : Nat) : quota k R Q=live k R (rounds R Q) := by
  unfold quota Rated.seats quantity rounds phases live batch line
  simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

structure Setup (k R J Q : Nat) : Prop where
  rows : 0<k
  width : 0<R
  stages : 0<J
  count : 0<Q

theorem divided (nj : 0<J) (r Q : Nat) : r*J*Q/J=r*Q := by
  rw [Nat.mul_right_comm]
  exact Nat.div_eq_of_lt_le (Nat.le_refl _) (by rw [Nat.succ_mul];omega)

def partition (R Q : Nat) (nj : 0<J) : Cuts (rounds R Q) (blocks R J) where
  start := fun i => i*Q/J
  zero := by simp
  asc := fun _ _ e => divide_mono nj (Nat.mul_le_mul_right Q e)
  last := divided nj _ _

theorem part_phase (nj : 0<J) (nq : 0<Q) (hi : i<rounds R Q) :
    (partition R Q nj).part i / J = i/Q := by
  let f := partition R Q nj
  have exact' (r) : r≤f.part i/J ↔ r≤i/Q := by
    rw [Nat.le_div_iff_mul_le nj,Nat.le_div_iff_mul_le nq,f.earlier hi]
    change r*J*Q/J≤i ↔ _
    rw [divided nj]
  exact Nat.le_antisymm ((exact' _).mp (Nat.le_refl _)) ((exact' _).mpr (Nat.le_refl _))

theorem width_bound (nj : 0<J) (R Q t : Nat) :
    Q/J≤(partition R Q nj).width t ∧ (partition R Q nj).width t≤Q/J+1 := by
  let f := partition R Q nj
  have a := Nat.div_add_mod (t*Q) J
  have b := Nat.div_add_mod ((t+1)*Q) J
  have c := Nat.div_add_mod Q J
  have d := Nat.mod_lt (t*Q) nj
  have e := Nat.mod_lt ((t+1)*Q) nj
  have g := Nat.mod_lt Q nj
  change J*f.start t+_=t*Q at a
  change J*f.start (t+1)+_=(t+1)*Q at b
  conv at b => rhs;rw [Nat.succ_mul]
  have low : J*(f.start t + Q/J)≤J*f.start (t+1) := by
    by_cases bad : f.start (t+1)<f.start t+Q/J
    · have h := Nat.mul_le_mul_left J bad
      rw [Nat.mul_succ,Nat.mul_add] at h
      omega
    exact Nat.mul_le_mul_left _ (by omega)
  have high : J*f.start (t+1)≤J*(f.start t + Q/J + 1) := by
    by_cases bad : f.start t+Q/J+1<f.start (t+1)
    · have h := Nat.mul_le_mul_left J bad
      rw [Nat.mul_succ,Nat.mul_succ,Nat.mul_add] at h
      omega
    exact Nat.mul_le_mul_left _ (by omega)
  have low' := Nat.le_of_mul_le_mul_left low nj
  have high' := Nat.le_of_mul_le_mul_left high nj
  have := Nat.zero_le (Q/J)
  change Q/J≤f.start (t+1)-f.start t ∧ f.start (t+1)-f.start t≤Q/J+1
  omega

theorem Setup.full (z : Setup k R J Q) : Full k R (rounds R Q) :=
  ⟨z.rows,z.width,Nat.mul_pos (Nat.mul_pos z.width z.width) z.count⟩

theorem Setup.pos (z : Setup k R J Q) : 0<quota k R Q := by
  rw [lengths]
  exact z.full.livePos

#print axioms part_phase
#print axioms width_bound
end Ticket.Fold

