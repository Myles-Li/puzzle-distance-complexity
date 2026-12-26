-- 指数异常集版本。每个原盘仍用相同的保护阈值和总过量账单。
import sparse.ScaleFinal
import sparse.TailTypical
namespace Ticket.Scale
open SlideCore SharedGrid Freight SharedLine Rated RatedLine ExactShift
open SampleFlux (Roster opt rawMD weighted readers wins)
variable {n u i j x l M : Nat} {B : Nat → Board}

def factorE (u : Nat) := 2^(u/65536)
def testCount (u : Nat) := 2*u^25

theorem exp_all (big : start≤u) : factorE u*(64*u^33) ≤ 2^(minLoad u) := by
  let d := minLoad u
  let m := d/64
  have lm : 16≤m := by dsimp only [m,d,minLoad];unfold start at big;omega
  have x : u≤2^(12+m) := by
    have z := pow64 lm
    have l : u≤4096*(d+1) := by dsimp only [d,minLoad];omega
    rw [Nat.pow_add,show 2^12=4096 by decide];omega
  have v := Nat.pow_le_pow_left x 33
  have h : u/65536+(6+(12+m)*33) ≤ d := by dsimp only [m,d,minLoad] at lm ⊢;omega
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 64 v)) ?_
  rw [factorE,←Nat.pow_mul,show 64=2^6 by decide,←Nat.pow_add,←Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) h

namespace Big

theorem ext_count (e : Big n u) (i : Nat) (ih : i≤8) :
    (panels u e.pos).extent (bursts u (stages u)) i≤testCount u := by
  rw [Pieces.extent,Pieces.area,burst_base,Nat.mul_assoc,testCount]
  change 2*(base u*(u^i*u^i))≤2*u^25
  rw [base,←Nat.pow_add,←Nat.pow_add]
  exact Nat.mul_le_mul_left _ (e.raise (by omega))

theorem total_count (e : Big n u) :
    factorE u*(Guide.checks (bins u) u (stages u)+9*(testCount u+testCount u))≤2^(minLoad u) := by
  refine Nat.le_trans (Nat.mul_le_mul_left _ ?_) (exp_all e.size)
  have q := estimate (bins u) (base u) e.kpos
  have p : base u*(bins u*bins u*bins u)=u^33 := by
    unfold base bins;simp only [←Nat.pow_add]
  rw [p] at q
  have z := e.raise (i:=25) (j:=33) (by decide)
  rw [Guide.checks,burst_base,testCount];omega

theorem exp_sample (e : Big n u) (g : Fixed n u) (roster : Roster (Regular n) M B) :
    factorE u*total M (fun i => indicator (¬check e g (B i))) ≤ M := by
  have l : minLoad u+1≤u*u := by
    have := Nat.le_mul_of_pos_right u e.pos
    have := e.large;unfold minLoad;omega
  have x := Nat.le_trans (Nat.mul_le_mul_right _ l) e.real_bound
  exact (g.robust _ roster e.margins e.root e.ext_count x).discard e.total_count

theorem exp_legal (e : Big n u) (g : Fixed n u) (roster : Roster (Regular n) M B) :
    factorE u*weighted n M B (fun A => indicator (¬check e g A)) ≤ 2*readers n M B :=
  Guide.legal_filter (x:=1) roster e.nbig (by rw [Nat.one_mul];exact e.exp_sample g roster)

theorem exp_opt (e : Big n u) (roster : Roster (Regular n) M B) :
    factorE u*weighted n M B (fun A => indicator (rawMD n A+Scale.allowance n u<opt n A)) ≤
      2*readers n M B := by
  obtain ⟨g⟩ := guide e.program
  refine Nat.le_trans (Nat.mul_le_mul_left _ (SampleFlux.weighted_limit ?_)) (e.exp_legal g roster)
  rintro A ⟨p,w⟩
  by_cases h : rawMD n A+Scale.allowance n u<opt n A
  · have fail : ¬check e g A := by
      intro yes
      have z := SampleFlux.opt_le (e.all_runs g A yes p w)
      rw [SampleFlux.legal_md w] at h
      omega
    rw [yes h,yes fail];exact Nat.le_refl _
  rw [no h];exact Nat.zero_le _

#print axioms exp_legal
#print axioms exp_opt
end Big

theorem exponential (n : Nat) (size : start^17≤n) :
    ∃ u, ∃ e : Big n u,
      (upper n u)^17 ≤ C^17*(n^42*((n.log2+2)^34)) ∧
      (∀ M B, Roster (Regular n) M B →
        weighted n M B (opt n) ≤ weighted n M B (rawMD n) + readers n M B*upper n u ∧
        factorE u*weighted n M B (fun A => indicator (rawMD n A+allowance n u<opt n A)) ≤
          2*readers n M B) ∧
      ∃ g : Fixed n u,
        (∀ M B, Roster (Regular n) M B →
          factorE u*weighted n M B (fun A => indicator (¬check e g A)) ≤ 2*readers n M B) ∧
        ∀ A, check e g A → ∀ p, SlideCore.Solvable n A p →
          Run n A id p (corner n) (md n A p+allowance n u) := by
  obtain ⟨u,e⟩ := choose size
  obtain ⟨g⟩ := guide e.program
  exact ⟨u,e,order e,fun _ _ r => ⟨(e.solution r).1,e.exp_opt r⟩,g,fun _ _ => e.exp_legal g,e.all_runs g⟩

#print axioms exponential
end Ticket.Scale
