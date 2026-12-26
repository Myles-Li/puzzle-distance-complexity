-- SPDX-License-Identifier: MIT
import HammingLayout

/-! 从布尔公式直达普通滑块的单实例接合。
    上游只留交叉接线和静态图纸，未输入距离公式、最短性、路径和解码器。 -/
namespace PuzzleLogic
open Physical (Pos Board RootPlan)
open SwitchCost
variable {s a b m t : Nat}

instance eqRawGate (f : Statement s (Fin a)) : DecidableEq (rawLogic f).G :=
  (rawLogic f).eqGate

def rawChange (f : Statement s (Fin a)) :
    Change (Holds f) (AIGModel (rawLogic f).schedule (rawPin a)) where
  expand q y := rawInput false q y
  project _ x := rawProof x
  good q y h := ⟨raw_make f q y h false,fun _ => rfl⟩
  sound q x h := by
    have eq : rawQuery x=q := funext h.2
    have same := (raw_eval f x).mp h.1
    rwa [eq] at same

structure Diagram (f : Statement s (Fin a)) where
  T : Type
  [deq : DecidableEq T]
  wire : ArcNet.Network T
  φ : AIG.Vertex (Raw s a) (rawLogic f).G → T
  program : AIG.Program (rawLogic f).net (rawEnum s a) (rawLogic f).gates wire φ
  side : Nat
  blank : Pos side
  input : Bits s → Board side
  root : Bits s → RootPlan
  base : Nat
  sheets : Sheets (rawLogic f).schedule program none (rawPin a) blank input root base
  gates : Gates input

namespace Diagram
attribute [local instance] Diagram.deq
variable {f : Statement s (Fin a)} (d : Diagram f)

def panel : Panel s :=
  ⟨d.side,turn d.blank,turn_corner d.blank (d.sheets.fixed (zeros s)).home,
    d.base,fun z => transform (d.input z),d.gates.rotate⟩

theorem valid : d.panel.Valid (Holds f) :=
  (d.sheets.embed.change (rawChange f)).rotate

theorem exact (h : Feasible (Holds f)) (z : Bits s) (j : Nat) :
    Exact d.panel.rule (d.panel.board z) (d.panel.base+2*j) ↔ Nearest (Holds f) z j :=
  ((show Embed _ _ _ _ from d.valid).ordinary h).exact h z j

theorem shortest (h : Feasible (Holds f)) (z : Bits s) (w : List (Pos d.side))
    (opt : Optimal d.panel.rule (d.panel.board z) w) :
    ∃ q y, Holds f q y ∧ w.length=d.base+2*distance z q ∧
      ∀ v u, Holds f v u → distance z q≤distance z v := by
  have e := (show Embed _ _ _ _ from d.valid).ordinary h
  obtain ⟨q,y,ok,t⟩ := e.extract h opt.1
  have small (v : Bits s) (u : Bits a) (a : Holds f v u) :
      d.panel.rule.size w≤d.panel.base+2*distance z v := by
    obtain ⟨p,valid,cost⟩ := e.make z v u a
    exact Nat.le_trans (opt.2.2 _ valid) (Nat.le_of_eq cost)
  change d.panel.base+2*distance z q≤d.panel.rule.size w at t
  exact ⟨q,y,ok,Nat.le_antisymm (small _ _ ok) t,
    fun v u a => by have := small v u a; omega⟩

end Diagram

/-- 使用保护版图纸。未给出所有输入都有这种图纸的假设。 -/
def realized {f : Statement s (Fin a)} (d : Diagram (parityForm f)) : Panel s :=
  d.panel.closed

theorem realized_ok {f : Statement s (Fin a)} (d : Diagram (parityForm f)) :
    (realized d).Valid (Holds f) :=
  d.panel.valid_closed f d.valid

theorem actualSingle (f : Form (Fin a)) (d : Diagram (parityForm (singletonForm f))) :
    let u := realized d
    (Within u.rule (u.board zero1) u.base ↔ ∃ y, sat f y) ∧
    ∃ w, u.rule.valid (u.board zero1) w ∧ w.length=u.base+2 ∧
      (Optimal u.rule (u.board zero1) w ↔ ¬∃ y, sat f y) ∧
      (Exact u.rule (u.board zero1) (w.length-2) ∨ Exact u.rule (u.board zero1) w.length) := by
  have e := Embed.change (realized_ok d) (Change.same (fun q y => (singleton_eval f q y).symm))
  have h := e.ordinary ⟨one1,zeros a,Or.inl rfl⟩
  obtain ⟨w,v,l⟩ := oneWalk h (zeros a)
  obtain ⟨opt,_,promise⟩ := oneOptimal h (zeros a) v l
  exact ⟨oneThreshold h (zeros a),w,v,l,opt,promise⟩

theorem actualDP (f : Form (Fin a)) (g : Form (Fin b))
    (d : Diagram (parityForm (Builder.twoFormula f g))) :
    let u := realized d
    Exact u.rule (u.board zero2) (u.base+2) ↔ (∃ y, sat f y) ∧ ¬∃ z, sat g z := by
  have c := (pairChange f g).comp ((chunk a b).reindex (pairForm f g))
  have e := Embed.change (realized_ok d) c
  exact twoDP (e.ordinary ⟨one2,(zeros a,zeros b),Or.inl rfl,Or.inl rfl⟩) (zeros a,zeros b)

theorem actualWorst (f : Statement s (Fin a)) (d : Diagram (parityForm (guardForm f))) :
    let u := realized d
    let C := u.items zero1
    (WorstLE u.rule C u.base ↔ ∀ x, ∃ y, Holds f x y) ∧
    (¬WorstLE u.rule C u.base ↔ ∃ x, ∀ y, ¬Holds f x y) ∧
    (Worst u.rule C u.base ↔ ∀ x, ∃ y, Holds f x y) ∧
    (Worst u.rule C (u.base+2) ↔ ∃ x, ∀ y, ¬Holds f x y) ∧
    Number C (2^s) ∧ ∀ A, C A → Reach u.rule A ∧ A u.blank=u.blank := by
  have e := Embed.change (realized_ok d) (Change.same (fun q y => (guard_eval f q y).symm))
  exact boardSafe e (realized d).gates (zeros a)

theorem actualCount (f : Statement s (Fin a)) (d : Diagram (parityForm (guardForm f))) (k : Nat) :
    let u := realized d
    let C := u.items zero1
    (Number (fun p => C p ∧ Reach u.rule p ∧ Within u.rule p u.base) k ↔
      Number (fun x => ∃ y, Holds f x y) k) ∧
    (Number (fun p => C p ∧ Reach u.rule p ∧ ¬Within u.rule p u.base) k ↔
      Number (fun x => ¬∃ y, Holds f x y) k) := by
  have e := Embed.change (realized_ok d) (Change.same (fun q y => (guard_eval f q y).symm))
  exact boardCount e (realized d).gates (zeros a) k

theorem actualMaxMin {H : Bits s → Bits a → Prop} {c : Bits s → Bits a → Nat}
    {f : CostGraph s m (Fin a)} (g : Represents f H c)
    (d : Diagram (parityForm (matrixNet (Indexing.fin a) f)))
    (small : ∀ x y, H x y → c x y≤m) (total : ∀ x, ∃ y, H x y)
    {v : Nat} (h : MaxMin H c v) :
    let u := realized d
    Worst u.rule (u.items (zeros m)) (u.base+2*v) :=
  boardMaxMin (Embed.change (realized_ok d) (netChange (Indexing.fin a) g))
    (realized d).gates small total h

theorem actualD2 (F : Statement s (Fin a)) (G : Statement t (Fin b))
    (d : Diagram (parityForm (dualNet (Indexing.fin a) (Indexing.fin b) F G))) :
    let u := realized d
    Worst u.rule (u.items (zeros 2)) (u.base+2) ↔ AllYes (runForm F) ∧ ¬AllYes (runForm G) :=
  boardD2 _ _ (zeros a,zeros b) (Embed.change (realized_ok d)
    (dualNetChange (Indexing.fin a) (Indexing.fin b) F G)) (realized d).gates

theorem actualNP (p : Questions (Fin a) Empty s) (d : Diagram (parityForm (npNet p))) (v : Nat) :
    let u := realized d
    Exact u.rule (u.board (zeros (maxAnswer s))) v → readMin s u.base v=honest (npTree p) :=
  npRead p (realized_ok d)

theorem actualSigma (p : Questions (Fin a) (Fin b) s)
    (d : Diagram (parityForm (sigmaNet p))) (v : Nat) :
    let u := realized d
    Worst u.rule (u.items (zeros (maxAnswer s))) v → readMax s u.base v=honest (sigmaTree p) :=
  sigmaRead p (realized_ok d) (realized d).gates

theorem actualGame (t : Bits s) (f : Form (Fin s))
    (d : Diagram (parityForm (Builder.gameNet t f))) :
    let u := realized d
    alternating s (fun x y => Within u.rule (u.board (cmd (cat x y))) u.base) ↔
      quantified t (sat f) := by
  have e := Embed.change (realized_ok d)
    ((gameChange t f).comp (Indexing.empty.reindex _))
  exact strategy t (sat f) (e.ordinary (safeFeasible _ ()))

#print axioms rawChange
#print axioms Diagram.valid
#print axioms Diagram.shortest
#print axioms actualSingle
#print axioms actualDP
#print axioms actualWorst
#print axioms actualCount
#print axioms actualMaxMin
#print axioms actualD2
#print axioms actualNP
#print axioms actualSigma
#print axioms actualGame
end PuzzleLogic
