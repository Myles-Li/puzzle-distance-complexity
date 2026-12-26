-- 同一逐盘滑步预算的平均超额和指数小异常率，最短距离是其逐盘下界。
import sparse.CrossEvery
namespace Ticket.Fold.Unit
open SlideCore SharedGrid Freight SharedLine Rated ExactShift
open SampleFlux (Roster opt rawMD readers wins legal_md)
open Ticket.Scale (Est)
variable {n u i j x l M : Nat} {B : Nat → Board} {A : Board} {p : Cell}

variable {d : Nat} {F : Board → Nat}
theorem Control.point (e : Control n u d F) {A : Board} (ok : wins n A) :
    rawMD n A≤opt n A ∧ opt n A≤F A := by
  obtain ⟨p,r⟩ := SampleFlux.opt_spec ok
  have sol : SlideCore.Solvable n A p := ⟨_,r.1⟩
  rw [legal_md sol]
  exact ⟨md_lower r.1,SampleFlux.opt_le (e.2.1 _ _ sol)⟩

theorem Control.opt_rare (e : Control n u d F) (roster : Roster (Regular n) M B) :
    factorE u*SampleFlux.weighted n M B (fun A => indicator (rawMD n A+d<opt n A))≤2*readers n M B := by
  refine Nat.le_trans (Nat.mul_le_mul_left _ (SampleFlux.weighted_limit ?_)) (e.2.2 _ _ roster).2
  intro A ok
  by_cases v : rawMD n A+d<opt n A
  · rw [yes v,yes (Nat.lt_of_lt_of_le v (e.point ok).2)];exact Nat.le_refl _
  rw [no v];exact Nat.zero_le _

theorem main (n : Nat) (n5 : 5≤n) :
    (∃ M B, Roster (Regular n) M B) ∧
    ∃ u d F, u^20≤n ∧ n<(u+1)^20 ∧
      d^5≤C^5*(n^12*((n.log2+2)^25)) ∧
      (∀ A p, SlideCore.Solvable n A p → Run n A id p (corner n) (F A)) ∧
      ∀ M B, Roster (Regular n) M B →
        0<readers n M B ∧
        3*SampleFlux.weighted n M B (rawMD n) + readers n M B * (2*n+3*(n-1)) =
          readers n M B * (2*(n^3)) ∧
        SampleFlux.weighted n M B (rawMD n)≤SampleFlux.weighted n M B (opt n) ∧
        SampleFlux.weighted n M B (opt n)≤SampleFlux.weighted n M B F ∧
        SampleFlux.weighted n M B F≤SampleFlux.weighted n M B (rawMD n)+readers n M B*d ∧
        factorE u*SampleFlux.weighted n M B (fun A => indicator (rawMD n A+d<F A))≤2*readers n M B ∧
        factorE u*SampleFlux.weighted n M B (fun A => indicator (rawMD n A+d<opt n A))≤2*readers n M B := by
  obtain ⟨exist,u,d,F,lo,hi,e⟩ := every n n5
  refine ⟨exist,u,d,F,lo,hi,e.1,e.2.1,?_⟩
  intro M B roster
  obtain ⟨mean,rare⟩ := e.2.2 _ _ roster
  exact ⟨positive roster n5,SampleFlux.expected_MD n5 roster,
    SampleFlux.weighted_limit (fun _ h => (e.point h).1),
    SampleFlux.weighted_limit (fun _ h => (e.point h).2),mean,rare,e.opt_rare roster⟩

#print axioms main
end Ticket.Fold.Unit


