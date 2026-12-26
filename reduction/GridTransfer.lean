-- SPDX-License-Identifier: MIT
import GridEngine
import CompassGrid
/-!
从源公式、费用电路、询问树和交替博弈直接给定实盘。
以下定理的参数均不再带有图纸、编译器或上游正确性假设。
-/
namespace Grid
open PuzzleLogic SwitchCost
variable {s a b m t : Nat}

theorem compileDP (f : Form (Fin a)) (g : Form (Fin b)) :
    let u := compile (Builder.twoFormula f g)
    Exact u.rule (u.board zero2) (u.base+2) ↔ (∃ y, sat f y) ∧ ¬∃ z, sat g z := by
  have c := (pairChange f g).comp ((chunk a b).reindex (pairForm f g))
  have e := Embed.change (engine (Builder.twoFormula f g)).embed c
  exact twoDP (e.ordinary ⟨one2,(zeros a,zeros b),Or.inl rfl,Or.inl rfl⟩) (zeros a,zeros b)

theorem compileWorst (f : Statement s (Fin a)) :
    let u := compile (guardForm f)
    let C := u.items zero1
    (WorstLE u.rule C u.base ↔ ∀ x, ∃ y, Holds f x y) ∧
    (¬WorstLE u.rule C u.base ↔ ∃ x, ∀ y, ¬Holds f x y) ∧
    (Worst u.rule C u.base ↔ ∀ x, ∃ y, Holds f x y) ∧
    (Worst u.rule C (u.base+2) ↔ ∃ x, ∀ y, ¬Holds f x y) ∧
    Number C (2^s) ∧ ∀ A, C A → Reach u.rule A ∧ A u.blank=u.blank := by
  have e := Embed.change (engine (guardForm f)).embed (Change.same (fun q y => (guard_eval f q y).symm))
  exact boardSafe e (compile (guardForm f)).gates (zeros a)

theorem compileCount (f : Statement s (Fin a)) (k : Nat) :
    let u := compile (guardForm f)
    let C := u.items zero1
    (Number (fun p => C p ∧ Reach u.rule p ∧ Within u.rule p u.base) k ↔
      Number (fun x => ∃ y, Holds f x y) k) ∧
    (Number (fun p => C p ∧ Reach u.rule p ∧ ¬Within u.rule p u.base) k ↔
      Number (fun x => ¬∃ y, Holds f x y) k) := by
  have e := Embed.change (engine (guardForm f)).embed (Change.same (fun q y => (guard_eval f q y).symm))
  exact boardCount e (compile (guardForm f)).gates (zeros a) k

theorem compileMaxMin {H : Bits s → Bits a → Prop} {c : Bits s → Bits a → Nat}
    {f : CostGraph s m (Fin a)} (g : Represents f H c)
    (small : ∀ x y, H x y → c x y≤m) (total : ∀ x, ∃ y, H x y)
    {v : Nat} (h : MaxMin H c v) :
    let u := compile (matrixNet (Indexing.fin a) f)
    Worst u.rule (u.items (zeros m)) (u.base+2*v) :=
  boardMaxMin (Embed.change (engine (matrixNet (Indexing.fin a) f)).embed (netChange (Indexing.fin a) g))
    (compile (matrixNet (Indexing.fin a) f)).gates small total h

theorem compileD2 (F : Statement s (Fin a)) (G : Statement t (Fin b)) :
    let u := compile (dualNet (Indexing.fin a) (Indexing.fin b) F G)
    Worst u.rule (u.items (zeros 2)) (u.base+2) ↔ AllYes (runForm F) ∧ ¬AllYes (runForm G) :=
  boardD2 _ _ (zeros a,zeros b) (Embed.change (engine (dualNet (Indexing.fin a) (Indexing.fin b) F G)).embed
    (dualNetChange (Indexing.fin a) (Indexing.fin b) F G)) (compile (dualNet (Indexing.fin a) (Indexing.fin b) F G)).gates

theorem compileNP (p : Questions (Fin a) Empty s) (v : Nat) :
    let u := compile (npNet p)
    Exact u.rule (u.board (zeros (maxAnswer s))) v → readMin s u.base v=honest (npTree p) :=
  npRead p (engine (npNet p)).embed

theorem compileSigma (p : Questions (Fin a) (Fin b) s) (v : Nat) :
    let u := compile (sigmaNet p)
    Worst u.rule (u.items (zeros (maxAnswer s))) v → readMax s u.base v=honest (sigmaTree p) :=
  sigmaRead p (engine (sigmaNet p)).embed (compile (sigmaNet p)).gates

theorem compileGame (t : Bits s) (f : Form (Fin s)) :
    let u := compile (Builder.gameNet t f)
    alternating s (fun x y => Within u.rule (u.board (cmd (cat x y))) u.base) ↔
      quantified t (sat f) := by
  have e := Embed.change (engine (Builder.gameNet t f)).embed
    ((gameChange t f).comp (Indexing.empty.reindex _))
  exact strategy t (sat f) (e.ordinary (safeFeasible _ ()))

#print axioms compileDP
#print axioms compileWorst
#print axioms compileCount
#print axioms compileMaxMin
#print axioms compileD2
#print axioms compileNP
#print axioms compileSigma
#print axioms compileGame

/-- 一元代价目标既可读最小值，也可从任意最短路恢复最小化见证。 -/
theorem price_answer (f : Form (Fin a)) (c : Fin m → Form (Fin a))
    (cost : Bits a → Nat) (h : ∃ y, sat f y)
    (ok : ∀ y, sat f y → ∀ i, Form.eval y (c i)=unary m (cost y) i)
    (small : ∀ y, sat f y → cost y≤m) (v : Nat) :
    let d := compile (priceForm f c)
    (Exact d.rule (d.board (zeros m)) (d.base+2*v) ↔ Parses (sat f) cost v) ∧
    ∀ w, Optimal d.rule (d.board (zeros m)) w →
    let y := (decode (priceForm f c) (zeros m) w).2
    sat f y ∧ w.length=d.base+2*cost y ∧ ∀ z, sat f z → cost y≤cost z := by
  let u := (transfer (priceForm f c)).change
    (Change.same (fun q y => (price_eval _ _ cost ok q y).symm))
  refine ⟨priceValue u.embed small h v,?_⟩
  intro w opt
  have win := u.bestWitness small h (w:=w) opt
  simp only [u,Engine.change,Change.same,decode] at win ⊢
  exact win

theorem answer_np (p : Questions (Fin a) Empty s) :
    let d := compile (npNet p)
    Exact d.rule (d.board (zeros (maxAnswer s)))
      (d.base+2*(maxAnswer s-rank (honest (npTree p)))) := by
  have v := transcriptMin (npTree p) (zeros a)
  obtain ⟨x,h,_⟩ := v.1
  have e := (transfer (npNet p)).change (npChange p)
  exact (priceValue e.embed (fun _ _ => Nat.sub_le _ _) ⟨x,h⟩ _).mpr v

theorem answer_sigma (p : Questions (Fin a) (Fin b) s) :
    let d := compile (sigmaNet p)
    Worst d.rule (d.items (zeros (maxAnswer s))) (d.base+2*rank (honest (sigmaTree p))) := by
  have t : ∀ _ : Bits (HistSize s a), ∃ _ : Fin s → Bits b, True :=
    fun _ => ⟨fun _ => zeros b,trivial⟩
  have e := (engine (sigmaNet p)).change (sigmaChange p)
  exact boardMaxMin e.embed (compile (sigmaNet p)).gates (fun x y _ => rewardSmall _ x y)
    t (transcriptMaxMin _ (zeros b))

#print axioms price_answer
#print axioms answer_np
#print axioms answer_sigma


end Grid
