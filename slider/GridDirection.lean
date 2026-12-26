-- SPDX-License-Identifier: MIT
import GridOriented

/-!
新版整数格布局到方向问题。任意一个最优解的首尾给出同一位根值，
最优方向的可选性可以精确地从所有最近见证读出。
-/
namespace Grid
open Physical TileCharge PuzzleLogic SwitchCost TileNet.Frame
variable {m r : Nat} {Y Z : Type} {R : Bits m → Y → Prop} {S : Bits m → Z → Prop}
  {side : Y → Bool} {label : Z → Bool} {p : Panel m}

theorem Oriented.change (h : Oriented p S label) (code : Change R S)
    (go : ∀ q y, label (code.expand q y) = side y)
    (back : ∀ q x, side (code.project q x) = label x) : Oriented p R side := by
  refine ⟨h.complete,Embed.change h.valid code,?_,?_⟩
  · intro z q y yes
    rw [← go q y]
    exact h.write _ _ _ (code.good q y yes)
  intro z qs path len
  obtain ⟨q,x,ok,lo,tight⟩ := h.read z qs path len
  refine ⟨q,_,code.sound _ _ ok,lo,?_⟩
  rw [back]
  exact tight

namespace Braid
open DirectedTRVB AIG
variable {I G : Type} [DecidableEq I] [DecidableEq G]
    {d : Circuit I G} {is : Enum I} {gs : Enum G} {z : I}

theorem oriented (b : AIG.Frame.Blueprint d is gs z) (pick : Fin m → I)
    (one : _root_.Marked.Injective pick) (l : AIG.Layers d) :
    ∃ p : Panel m, p.side = Site.width b m ∧ Oriented p (AIGModel l pick) (fun x => x z) := by
  letI := b.q.eq
  have source := Site.ready b pick one (zeros m) (fun _ => []) (Nat.zero_le 1)
  obtain ⟨spec,names,slots,read⟩ := source
  obtain ⟨family⟩ := Family.build spec slots
  have home : emb (origin b.q.plan m (Site.wide d is gs z)) = corner0 := rfl
  exact ⟨family.panel home,rfl,
    family.oriented names read home rfl (Nat.le_refl _) (words b.q.plan pick one l _)⟩

abbrev DirectionOf (f : Form (PuzzleLogic.Raw m r)) :=
  AIG.Frame.Blueprint (control f).net (rawEnum m r) (control f).gates none

theorem direction {f : Form (PuzzleLogic.Raw m r)} (b : DirectionOf f) :
    ∃ p : Panel m, p.side ≤ extent m r f.size ∧ Oriented p (Directed f) Prod.fst := by
  obtain ⟨p,size,h⟩ := oriented b (rawPin r) (raw_distinct r) (control f).schedule
  refine ⟨p,?_,h.change (directChange f) (fun _ _ => rfl) (fun _ _ => rfl)⟩
  rw [size]
  apply Nat.le_trans (Site.span_cap b m)
  apply bound_mono m (x:=AIG.ports (rawEnum m r) (control f).gates)
  rw [AIG.ports,raw_size]
  have := (control_size f).1
  omega

#print axioms oriented
#print axioms direction
end Braid
end Grid
