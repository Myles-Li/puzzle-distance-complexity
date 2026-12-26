-- SPDX-License-Identifier: MIT
-- 同一个预算兼顾逐盘最坏界和强尾界。小尺寸直接使用对所有盘有效的确定性方案。
import SteerScale
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
namespace BoardSpread.Steer
open SharedLine SlideCore ExactShift Freight SharedGrid SampleFlux

open Ticket.Fold.Unit
variable {n u l M : Nat} {P : Nat → Board} {L : List Ticket.Watch}
    {e : Big n u} {g : Fixed n u}

def exceeds (n d : Nat) (F : Board → Nat) (X : Board) :=
  if rawMD n X+d<F X then 1 else 0

theorem strong (a : Guard e g L) (r : Roster (Regular n) M P) (l : Nat) :
    2^power u * weighted n M P (exceeds n (Ticket.Fold.Unit.upper n u)
      (billOf n u l (step u) L)) ≤ 8*readers n M P := by
  have h := scarce e.nbig r a.2.1 (show 0<step u from Nat.zero_lt_succ _) (dimensions e.hi).1
  refine Nat.le_trans (Nat.mul_le_mul_left _ (weighted_limit ?_)) h
  intro X _
  unfold exceeds unlikely
  split
  · rename_i high
    have b := Nat.min_le_left (allowance n u+spare n (2*changes n (step u) L X)) (K*(n*n*l))
    split
    · exact Nat.le_refl _
    rename_i s
    have limit := room_for_moves e (i:=changes n (step u) L X) (Nat.lt_of_not_ge s)
    unfold billOf at high
    omega
  exact Nat.zero_le _

def Joint (n d t : Nat) (F : Board → Nat) :=
  d^5≤C^5*(n^12*(n.log2+2)^25) ∧ n^4*(n.log2+1)^50≤20^50*t^5 ∧
  (∀ X p, SlideCore.Solvable n X p → Run n X id p (corner n) (F X) ∧
    (F X-rawMD n X)^2≤K^2*n^5) ∧
  ∀ M P, Roster (Regular n) M P →
    0<readers n M P ∧ 2^t*weighted n M P (exceeds n d F)≤8*readers n M P

theorem planned (e : Big n u) (g : Fixed n u) (rt : Root n l) :
    ∃ L, Guard e g L ∧ Joint n (Ticket.Fold.Unit.upper n u) (power u)
      (billOf n u l (step u) L) := by
  obtain ⟨L,a⟩ := arrange e g
  have log := log_both (n:=n) (by have := e.nbig;omega) (Nat.zero_lt_succ _)
    (Nat.le_of_lt e.hi) (by decide)
  refine ⟨L,a,Ticket.Fold.Unit.order e,power_bound e.hi log,?_,?_⟩
  · intro X p sol
    refine ⟨minroute a (Nat.zero_lt_succ _) rt sol,order_five rt ?_⟩
    rw [billOf, Nat.add_sub_cancel_left]
    exact Nat.min_le_right _ _
  exact fun _ _ r => ⟨Ticket.Fold.Unit.positive r e.nbig,strong a r l⟩

theorem every_size (n : Nat) (hn : 5≤n) :
    (∃ M P, Roster (Regular n) M P) ∧ ∃ d t F, Joint n d t F := by
  refine ⟨all_permutations n,?_⟩
  obtain ⟨l,rt⟩ := root_exists n
  by_cases sm : n<start^20
  · obtain ⟨u,_,hi⟩ := roots n
    have log := log_both (n:=n) (by omega) (Nat.zero_lt_succ _) (Nat.le_of_lt hi) (by decide)
    refine ⟨K*(n*n*l),power u,fun X => rawMD n X+K*(n*n*l),small_cost sm rt,
      power_bound hi log,?_,?_⟩
    · intro X p sol
      dsimp only
      rw [legal_md sol,Nat.add_sub_cancel_left]
      exact ⟨square_bound hn rt sol,order_five rt (Nat.le_refl _)⟩
    intro M P r
    exact ⟨Ticket.Fold.Unit.positive r hn,by simp [weighted,exceeds,zero_total]⟩
  obtain ⟨u,e⟩ := Ticket.Fold.Unit.choose (Nat.le_of_not_gt sm)
  obtain ⟨g⟩ := Ticket.Fold.guide e.program (Ticket.Fold.Unit.square u)
  obtain ⟨L,_,j⟩ := planned e g rt
  exact ⟨_,_,_,j⟩

#print axioms strong
#print axioms planned
#print axioms every_size
end BoardSpread.Steer

