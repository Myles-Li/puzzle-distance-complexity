-- 端到端定理。固定余量阈值逐盘可验，失败集合衰减为 u^(-2)，平均界由同一集合及普适回退合成。
import sparse.ScalePanels
namespace Ticket.Scale
open SlideCore SharedGrid Freight SharedLine Rated RatedLine ExactShift
open SampleFlux (Roster opt rawMD weighted readers wins)
variable {n u i j x l M : Nat} {B : Nat → Board}

def allowance (n u : Nat) := 200000000000000000000*(u^42*((height n+1)^2))
def backup (u : Nat) := 8*K*u^41
def combined (n u : Nat) := 2*(Scale.allowance n u+2*backup u)
def C := 1000000000000000000000
def upper (n u : Nat) := C*(u^42*((height n+1)^2))

abbrev Fixed (n u : Nat) :=
  Guide n (bins u) (bulk n u) u (pitch n u) (stages u) (packets n u)
def check (e : Big n u) (g : Fixed n u) :=
  g.regularSet (panels u e.pos) (minLoad u) (576*u^42)

namespace Big
theorem pay_all (e : Big n u) :
    9000000*((Guide.overhead (panels u e.pos) n (bulk n u) u (pitch n u) (stages u)
    (packets n u)+576*u^42)+moveFee n u) ≤ Scale.allowance n u := by
  have m := (e.number 576).mul (Est.exactPow (height n) 42 e.pos)
  have p := (e.other_bound.add m).add e.move_cost
  have z := (e.number 9000000).mul p
  exact (z.mono (p:=42) (q:=2) (a:=200000000000000000000)
    (by decide) (by decide) (by decide)).cap

theorem all_runs (e : Big n u) (g : Fixed n u) (A : Board)
    (test : check e g A) (p : Cell) (sol : SlideCore.Solvable n A p) :
    Run n A id p (corner n) (md n A p+Scale.allowance n u) :=
  g.regular_run _ e.levels test e.pay_all sol

theorem frequent (e : Big n u) (g : Fixed n u) (roster : Roster (Regular n) M B) :
    (u*u)*total M (fun i => indicator (¬check e g (B i))) ≤ 2*M :=
  g.sample _ roster e.margins e.root e.wide e.real_bound

theorem legal (e : Big n u) (g : Fixed n u) (roster : Roster (Regular n) M B) :
    (u*u)*weighted n M B (fun A => indicator (¬check e g A)) ≤ 4*readers n M B :=
  Guide.legal_filter (x:=2) roster e.nbig (e.frequent g roster)

theorem tail (e : Big n u) (rt : Root n l) :
    K*(n*n*l) ≤ (u*u)*backup u := by
  have lt : l≤2*base u := by
    by_cases a : l≤2*base u
    · exact a
    have r := Nat.mul_le_mul (Nat.le_of_not_ge a) (Nat.le_of_not_ge a)
    rw [square_mul] at r
    have upper : u^17 ≤ base u*base u := by
      unfold base;rw [←Nat.pow_add];exact e.raise (by decide)
    have := e.upper;have := rt.1;have := e.basepos
    have := Nat.mul_pos e.basepos e.basepos
    omega
  refine Nat.le_trans (Nat.mul_le_mul_left K (Nat.mul_le_mul e.upper2 lt)) (Nat.le_of_eq ?_)
  have pow : u^34*base u=(u*u)*u^41 := by
    rw [base,←Nat.pow_two u,←Nat.pow_add,←Nat.pow_add]
  rw [backup,show 8=4*2 by decide]
  have f : 4*u^34*(2*base u)=4*2*(u^34*base u) := by
    simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  rw [f,pow]
  simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem priced (e : Big n u) : combined n u ≤ Scale.upper n u := by
  have a : Amount u n (Scale.allowance n u) 42 2 200000000000000000000 := ⟨e.pos,Nat.le_refl _⟩
  have b : Amount u n (backup u) 41 0 (8*K) := Est.easy _ e.pos (Nat.le_refl _)
  have p := (e.number 2).mul (a.add ((e.number 2).mul b))
  exact (p.mono (p:=42) (q:=2) (a:=C) (by decide) (by decide) (by decide)).cap

theorem solution (e : Big n u) (roster : Roster (Regular n) M B) :
    weighted n M B (opt n) ≤ weighted n M B (rawMD n) + readers n M B*Scale.upper n u ∧
    (u*u)*weighted n M B (fun A => indicator (rawMD n A+Scale.allowance n u<opt n A)) ≤
      4*readers n M B := by
  obtain ⟨g⟩ := guide e.program
  obtain ⟨l,rt⟩ := root_exists n
  have success := e.all_runs g
  have sample := e.frequent g roster
  have mean := Guide.avg_rare roster e.nbig rt success sample (e.tail rt)
  exact ⟨Nat.le_trans mean (Nat.add_le_add_left (Nat.mul_le_mul_left _ e.priced) _),
    Guide.opt_rare roster e.nbig success sample⟩

#print axioms solution
#print axioms legal
end Big

theorem order (e : Big n u) :
    (upper n u)^17 ≤ C^17*(n^42*((n.log2+2)^34)) := by
  rw [upper,Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul]
  have w := Nat.pow_le_pow_left e.lo 42
  rw [←Nat.pow_mul,Nat.mul_comm 17 42] at w
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ w)

theorem all_large (n : Nat) (size : start^17≤n) :
    ∃ u, ∃ e : Big n u,
      (upper n u)^17 ≤ C^17*(n^42*((n.log2+2)^34)) ∧
      (∀ M B, Roster (Regular n) M B →
        weighted n M B (opt n) ≤ weighted n M B (rawMD n) + readers n M B*upper n u ∧
        (u*u)*weighted n M B (fun A => indicator (rawMD n A+Scale.allowance n u<opt n A)) ≤
          4*readers n M B) ∧
      ∃ g : Fixed n u,
        (∀ M B, Roster (Regular n) M B →
          (u*u)*weighted n M B (fun A => indicator (¬check e g A)) ≤ 4*readers n M B) ∧
        ∀ A, check e g A → ∀ p, SlideCore.Solvable n A p →
          Run n A id p (corner n) (md n A p+Scale.allowance n u) := by
  obtain ⟨u,e⟩ := choose size
  obtain ⟨g⟩ := guide e.program
  exact ⟨u,e,order e,fun _ _ => e.solution,g,fun _ _ => e.legal g,e.all_runs g⟩

#print axioms all_large
end Ticket.Scale
