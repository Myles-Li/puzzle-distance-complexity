-- 面向全部尺寸的均值与异常集。小盘直接使用 5/2 确定性回退，用大常数覆盖有限初段。
import sparse.CrossComplete
namespace Ticket.Fold.Unit
open SlideCore SharedGrid Freight SharedLine Rated ExactShift
open SampleFlux (Roster opt rawMD readers wins legal_md)
open Ticket.Scale (Est)
variable {n u i j x l M : Nat} {B : Nat → Board} {A : Board} {p : Cell}

theorem square_order {v w : Nat} (h : v^2≤w^2) : v≤w := by
  rw [Nat.pow_two,Nat.pow_two] at h
  apply Nat.le_of_not_gt
  intro gt
  have s := Nat.mul_lt_mul_of_pos_right gt (show 0<v by omega)
  exact Nat.not_lt_of_ge h (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt gt)) s)

theorem small_cost (size : n<start^20) (root : Root n l) :
    (K*(n*n*l))^5 ≤ C^5*(n^12*((n.log2+2)^25)) := by
  have p := order_five root (Nat.le_refl (K*(n*n*l)))
  have h := Nat.pow_le_pow_left p 5
  rw [Nat.mul_pow (K^2) (n^5) 5,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm 2 5,
    Nat.pow_mul] at h
  have t : n^25≤n^24*start^20 := by
    rw [show (25:Nat)=24+1 by decide,Nat.pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.le_of_lt size)
  have c : K^10*start^20≤C^10 := by decide
  have q : ((K*(n*n*l))^5)^2 ≤ (C^5*n^12)^2 := by
    refine Nat.le_trans h (Nat.le_trans (Nat.mul_le_mul_left (K^10) t) ?_)
    rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm (n^24),←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ c
  rw [←Nat.mul_assoc (C^5)]
  exact Nat.le_trans (square_order q) (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))

def Control (n u d : Nat) (F : Board → Nat) :=
  d^5≤C^5*(n^12*((n.log2+2)^25)) ∧
  (∀ A p, SlideCore.Solvable n A p → Run n A id p (corner n) (F A)) ∧
  ∀ M B, Roster (Regular n) M B →
    SampleFlux.weighted n M B F≤SampleFlux.weighted n M B (rawMD n)+readers n M B*d ∧
    factorE u*SampleFlux.weighted n M B (fun A => indicator (rawMD n A+d<F A))≤2*readers n M B

theorem short_control (n5 : 5≤n) (size : n<start^20) (root : Root n l) (u : Nat) :
    Control n u (K*(n*n*l)) (fun A => rawMD n A+K*(n*n*l)) := by
  refine ⟨small_cost size root,?_,?_⟩
  · intro A p sol
    dsimp only
    rw [legal_md sol]
    exact square_bound n5 root sol
  intro M B _
  constructor
  · exact Nat.le_of_eq (SampleFlux.legal_sum _ _ _ _ _)
  simp only [no (Nat.lt_irrefl _),SampleFlux.weighted,Nat.mul_zero,zero_total,Nat.zero_le]

theorem high_control (e : Big n u) (g : Fixed n u) (root : Root n l) :
    Control n u (upper n u) (budget e g l) := by
  refine ⟨order e,fun _ _ sol => solved e g root sol,?_⟩
  intro M B roster
  refine ⟨average e g root roster,
    Nat.le_trans (Nat.mul_le_mul_left _ (SampleFlux.weighted_limit ?_)) (rare e g l roster)⟩
  intro A _
  by_cases h : rawMD n A+upper n u<budget e g l A
  · have t : allowance n u≤upper n u := Nat.mul_le_mul_right _ (by decide)
    rw [yes h,yes (Nat.lt_of_le_of_lt (Nat.add_le_add_left t _) h)];exact Nat.le_refl _
  rw [no h];exact Nat.zero_le _

theorem every (n : Nat) (n5 : 5≤n) :
    (∃ M B, Roster (Regular n) M B) ∧
    ∃ u d F, u^20≤n ∧ n<(u+1)^20 ∧ Control n u d F := by
  refine ⟨SampleFlux.all_permutations n,?_⟩
  obtain ⟨u,lo,hi⟩ := roots n
  obtain ⟨l,root⟩ := root_exists n
  by_cases s : n<start^20
  · exact ⟨u,_,_,lo,hi,short_control n5 s root u⟩
  obtain ⟨v,e⟩ := choose (Nat.le_of_not_gt s)
  obtain ⟨g⟩ := guide e.program (square v)
  exact ⟨v,_,_,e.lo,e.hi,high_control e g root⟩

#print axioms every
end Ticket.Fold.Unit


