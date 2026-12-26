-- SPDX-License-Identifier: MIT
import GridMiddleCount

/-!
实际滑步费用。首个证书采用原字中心，可以从任意印刷字启动。
无效码字免费通过。即使没有原公式证书，也能从中心精确用 K+2 步还原。
-/
namespace Grid.Duo.Middle
open Physical PuzzleLogic SwitchCost
variable {q r d : Nat}

theorem paid (f : Statement q (Fin r)) (hd : 1≤d)
    (w : Code q d) (x : Bits q) (y : Bits r) (ok : Holds f x y) :
    let o := offer f hd
    ∃ qs : List (Pos o.n), o.rule.valid (plate f hd w) qs ∧
      qs.length=o.K+2*distance w (center d x) ∧ Starts qs true :=
  (made f hd).write w _ (true,y) ((at_center f hd x y).mpr ok)

theorem free (f : Statement q (Fin r)) (hd : 1≤d)
    (w v : Code q d) (out : ¬Matched hd v) :
    let o := offer f hd
    ∃ qs : List (Pos o.n), o.rule.valid (plate f hd w) qs ∧
      qs.length=o.K+2*distance w v ∧ Starts qs false :=
  (made f hd).write w _ _ (automatic f hd out)

theorem off_path (f : Statement q (Fin r)) (hd : 1≤d)
    (w : Code q d) (out : ¬Matched hd w) :
    let o := offer f hd
    ∃ qs : List (Pos o.n), o.rule.valid (plate f hd w) qs ∧
      qs.length=o.K ∧ Starts qs false := by
  have witness := free f hd w w out
  simpa only [ham_refl,Nat.mul_zero,Nat.add_zero] using witness

theorem backup (f : Statement q (Fin r)) (hq : 1≤q) (hd : 1≤d) (x : Bits q) :
    let o := offer f hd
    ∃ qs : List (Pos o.n), o.rule.valid (encoded f hd x) qs ∧
      qs.length=o.K+2 ∧ Starts qs false := by
  let i := start hd (⟨0,hq⟩ : Fin q)
  have witness := free f hd (center d x) _ (neighbor hd (fits hd x) i)
  simpa only [encoded,flip_cost,Nat.mul_one] using witness

theorem selected (f : Statement q (Fin r)) (hq : 1≤q) (hd : 1≤d)
    {w v : Code q d} {i : Bool} {y : Bits r}
    (b : BestSide (Directed (formula f hd)) w v (i,y)) :
    i=true ↔ Matched hd w ∧ ¬Failed f hd w := by
  have key := ((eval_formula f hd v i y).mp b.1).1
  by_cases fail : Failed f hd w
  · obtain ⟨⟨u,t,h,cost⟩,le⟩ := nearby f hq hd fail
    have a := b.2 _ _ h
    have e := le _ _ b.1
    have ne : w≠v := fun eq => by rw [eq,ham_refl] at e; omega
    have miss : ¬Matched hd v := fun hit => by
      have large := apart hd fail.1 hit ne
      omega
    rw [key]
    simp [miss,fail]
  obtain ⟨⟨u,t,h,cost⟩,_⟩ := best_here f hd fail
  have e := b.2 _ _ h
  have eq : w=v := ham_zero.mp (by omega)
  rw [key,←eq]
  simp [fail]

theorem forced (f : Statement q (Fin r)) (hq : 1≤q) (hd : 1≤d)
    (w : Code q d) (i : Bool) (pick : i=true ↔ Matched hd w ∧ ¬Failed f hd w) :
    let o := offer f hd
    Via o.blank (plate f hd w) i ∧ Must o.blank (plate f hd w) i ∧
      ∀ qs, Optimal o.rule (plate f hd w) qs → OnlySide o.blank qs i := by
  let o := offer f hd
  have force (v : Code q d) (y : Bool × Bits r)
      (h : BestSide (Directed (formula f hd)) w v y) : y.1=i := by
    rcases y with ⟨j,t⟩
    have e := (selected f hq hd h).trans pick.symm
    cases j <;> cases i <;> simp_all
  have sat := feasible f hq hd
  have both (qs : List (Pos o.n)) (opt : Optimal o.rule (plate f hd w) qs) :
      OnlySide o.blank qs i := by
    obtain ⟨v,y,b,_,u⟩ := (made f hd).decode sat w qs opt
    exact force _ _ b ▸ u
  have must : Must o.blank (plate f hd w) i := ((made f hd).must sat w i).mpr force
  refine ⟨?_,must,both⟩
  have prices := all_prices f hq hd _ ((output f hd).2.2.ok w)
  rcases prices with paid|paid <;>
    obtain ⟨qs,valid,len⟩ := paid.value <;>
    exact ⟨qs,(paid.optimal valid).mpr len,(both qs ((paid.optimal valid).mpr len)).starts⟩

theorem restricted (f : Statement q (Fin r)) (hq : 1≤q) (hd : 1≤d) :
    Single (offer f hd) := by
  intro A a
  refine ⟨all_prices f hq hd A a,?_⟩
  obtain ⟨w,rfl⟩ := (output f hd).2.2.onto _ a
  by_cases yes : Matched hd w ∧ ¬Failed f hd w
  · exact ⟨true,forced f hq hd w true (iff_of_true rfl yes)⟩
  exact ⟨false,forced f hq hd w false (by simp [yes])⟩

#print axioms paid
#print axioms free
#print axioms off_path
#print axioms backup
#print axioms selected
#print axioms forced
#print axioms restricted

end Grid.Duo.Middle
