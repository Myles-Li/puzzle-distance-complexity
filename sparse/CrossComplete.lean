-- 大尺寸的可观察判据、逐盘真实滑步、最短解、实际构造预算与两种尾概率。
import sparse.CrossFinal
namespace Ticket.Fold.Unit
open SlideCore SharedGrid Freight SharedLine Rated ExactShift
open SampleFlux (Roster opt rawMD readers wins legal_md)
open Ticket.Scale (Est)
variable {n u i j x l M : Nat} {B : Nat → Board} {A : Board} {p : Cell}

noncomputable def charge (e : Big n u) (g : Fixed n u) (l : Nat) (A : Board) :=
  allowance n u + K*(n*n*l)*indicator (¬check e g A)

noncomputable def budget (e : Big n u) (g : Fixed n u) (l : Nat) (A : Board) :=
  rawMD n A+charge e g l A

theorem solved (e : Big n u) (g : Fixed n u) (root : Root n l) (sol : SlideCore.Solvable n A p) :
    Run n A id p (corner n) (budget e g l A) := by
  rw [budget,legal_md sol,charge]
  by_cases test : check e g A
  · exact (e.all_runs g A test p sol).weaken (Nat.add_le_add_left (Nat.le_add_right _ _) _)
  rw [yes test,Nat.mul_one]
  exact (square_bound e.nbig root sol).weaken (Nat.add_le_add_left (Nat.le_add_left _ _) _)

theorem charge_le (e : Big n u) (g : Fixed n u) (root : Root n l) (roster : Roster (Regular n) M B) :
    Mean M B (charge e g l) (allowance n u+backup u) := by
  refine Mean.add (Mean.constant (fun _ _ => Nat.le_refl _)) ?_
  unfold Mean
  rw [total_mul]
  refine Nat.le_trans (Nat.mul_le_mul_right _ (e.backupCost root)) ?_
  rw [Nat.mul_comm (u*u),Nat.mul_assoc]
  refine Nat.le_trans (Nat.mul_le_mul_left _ (e.frequent g roster)) (Nat.le_of_eq ?_)
  simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem average (e : Big n u) (g : Fixed n u) (root : Root n l) (roster : Roster (Regular n) M B) :
    SampleFlux.weighted n M B (budget e g l) ≤ SampleFlux.weighted n M B (rawMD n)+readers n M B*upper n u := by
  have lower := Ticket.Guide.legal_filter (L:=1) (x:=allowance n u+backup u) (F:=charge e g l)
    roster e.nbig (by rw [Nat.one_mul,Nat.mul_comm _ M];exact charge_le e g root roster)
  rw [Nat.one_mul,Nat.mul_comm _ (readers _ _ _)] at lower
  simp only [SampleFlux.weighted,budget,Nat.mul_add,total_add]
  exact Nat.add_le_add (Nat.le_refl _) (Nat.le_trans lower (Nat.mul_le_mul_left _ e.priced))

theorem rare (e : Big n u) (g : Fixed n u) (l : Nat) (roster : Roster (Regular n) M B) :
    factorE u*SampleFlux.weighted n M B (fun A => indicator (rawMD n A+allowance n u<budget e g l A)) ≤
      2*readers n M B := by
  refine Nat.le_trans (Nat.mul_le_mul_left _ (SampleFlux.weighted_limit ?_)) (e.exp_legal g roster)
  intro A _
  by_cases test : check e g A
  · have z : budget e g l A = rawMD n A+allowance n u := by
      rw [budget,charge,no (fun h => h test),Nat.mul_zero,Nat.add_zero]
    rw [z,no (Nat.lt_irrefl _)];exact Nat.zero_le _
  rw [yes test]
  unfold indicator;split <;> omega

theorem sandwich (e : Big n u) (g : Fixed n u) (root : Root n l) (roster : Roster (Regular n) M B) :
    SampleFlux.weighted n M B (rawMD n)≤SampleFlux.weighted n M B (opt n) ∧
    SampleFlux.weighted n M B (opt n)≤SampleFlux.weighted n M B (budget e g l) ∧
    SampleFlux.weighted n M B (budget e g l)≤SampleFlux.weighted n M B (rawMD n)+readers n M B*upper n u := by
  refine ⟨SampleFlux.weighted_limit ?_,SampleFlux.weighted_limit ?_,average e g root roster⟩
  · intro A w
    obtain ⟨p,r⟩ := SampleFlux.opt_spec w
    rw [legal_md (p:=p) ⟨_,r.1⟩]
    exact md_lower r.1
  rintro A ⟨p,sol⟩
  exact SampleFlux.opt_le (solved e g root sol)

theorem exp_opt (e : Big n u) (g : Fixed n u) (root : Root n l) (roster : Roster (Regular n) M B) :
    factorE u*SampleFlux.weighted n M B (fun A => indicator (rawMD n A+allowance n u<opt n A)) ≤
      2*readers n M B := by
  refine Nat.le_trans (Nat.mul_le_mul_left _ (SampleFlux.weighted_limit ?_)) (rare e g l roster)
  rintro A ⟨p,sol⟩
  by_cases h : rawMD n A+allowance n u<opt n A
  · have r := SampleFlux.opt_le (solved e g root sol)
    rw [yes h,yes (Nat.lt_of_lt_of_le h r)]
    exact Nat.le_refl _
  rw [no h];exact Nat.zero_le _

theorem positive (roster : Roster (Regular n) M B) (n5 : 5≤n) : 0<readers n M B := by
  have size : 0<M := by
    obtain ⟨i,hi,_⟩ := roster.covers id (regular_id n)
    omega
  have h : 2*readers n M B=M := SampleFlux.half_all n5 roster
  omega

theorem complete (n : Nat) (large : start^20≤n) :
    (∃ M B, Roster (Regular n) M B) ∧
    ∃ u, ∃ e : Big n u, ∃ g : Fixed n u, ∃ l, Root n l ∧
      (upper n u)^5 ≤ C^5*(n^12*((n.log2+2)^25)) ∧
      (∀ A p, SlideCore.Solvable n A p → Run n A id p (corner n) (budget e g l A)) ∧
      (∀ A p, check e g A → SlideCore.Solvable n A p →
        Run n A id p (corner n) (md n A p+allowance n u)) ∧
      ∀ M B, Roster (Regular n) M B →
        0<readers n M B ∧
        3*SampleFlux.weighted n M B (rawMD n) + readers n M B * (2*n+3*(n-1)) =
          readers n M B * (2*(n^3)) ∧
        SampleFlux.weighted n M B (rawMD n)≤SampleFlux.weighted n M B (opt n) ∧
        SampleFlux.weighted n M B (opt n)≤SampleFlux.weighted n M B (budget e g l) ∧
        SampleFlux.weighted n M B (budget e g l)≤SampleFlux.weighted n M B (rawMD n)+readers n M B*upper n u ∧
        factorE u*SampleFlux.weighted n M B (fun A => indicator (¬check e g A)) ≤ 2*readers n M B ∧
        factorE u*SampleFlux.weighted n M B (fun A => indicator (rawMD n A+allowance n u<budget e g l A)) ≤
          2*readers n M B ∧
        factorE u*SampleFlux.weighted n M B (fun A => indicator (rawMD n A+allowance n u<opt n A)) ≤
          2*readers n M B := by
  obtain ⟨u,e⟩ := choose large
  obtain ⟨g⟩ := guide e.program (square u)
  obtain ⟨l,root⟩ := root_exists n
  refine ⟨SampleFlux.all_permutations n,u,e,g,l,root,order e,
    fun _ _ => solved e g root,fun A p test => e.all_runs g A test p,?_⟩
  intro M B roster
  obtain ⟨a,b,c⟩ := sandwich e g root roster
  exact ⟨positive roster e.nbig,SampleFlux.expected_MD e.nbig roster,a,b,c,
    e.exp_legal g roster,rare e g l roster,exp_opt e g root roster⟩

#print axioms complete
end Ticket.Fold.Unit


