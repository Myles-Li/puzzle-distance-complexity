-- SPDX-License-Identifier: MIT
-- 可满足时，最优费用等于稀疏坐标汉明距离再加根分支的偏置。任何最优走法的两端同向。
import TileSlide
namespace TileNet.Frame.Printed
open AIG DirectedTRVB Upper.Forge Physical
variable {I G B : Type} [DecidableEq I] [DecidableEq G] [DecidableEq B]
    {d : Circuit I G} {is : Enum I} {gs : Enum G} {f : ArcNet.Network B}
    {φ : Vertex I G → B} {z : I} {a : Tiles.Map} {m bias n : Nat}
    {p : AIG.Frame.Program d is gs z f φ} {pick : Fin m → I}
    {one : Marked.Injective pick} {seed : SwitchCost.Bits m}
    (h : Printed p pick one bias seed a n)
    {β : Pos n} (l : AIG.Layers d) (home : emb β=corner0)

theorem affordable (home : emb β=corner0) {x : I → Bool}
    (sat : eval l x=true) : h.price x ≤ h.kit.plan.limit := by
  obtain ⟨_,_,lab⟩ := AIG.Frame.forward l p sat
  have num : TileCharge.flaggedCount h.kit.plan.sw.active h.kit.plan.body≤h.kit.plan.M :=
    Nat.le_of_eq (h.slots.active h.placed)
  have bound := (h.placed.static home).within num (x z) (AIG.Frame.build l p x)
  exact Nat.le_trans (Nat.le_of_eq (h.slots.cost h.placed
    (read_input p pick one lab) (x z)).symm) bound

theorem thresholds (home : emb β=corner0) (satisfiable : ∃ x, eval l x=true) (k : Nat) :
    (∃ qs, Walk β (h.board β) β qs id β ∧ qs.length≤k) ↔
      ∃ x, eval l x=true ∧ h.price x≤k := by
  by_cases small : k≤h.kit.plan.limit
  · exact h.threshold l home k small
  obtain ⟨x,sat⟩ := satisfiable
  have fee := h.affordable l home sat
  obtain ⟨qs,walk,len,_⟩ := h.encode l home sat
  exact ⟨fun _ => ⟨x,sat,by omega⟩,fun _ => ⟨qs,walk,by omega⟩⟩

theorem best (home : emb β=corner0) (satisfiable : ∃ x, eval l x=true)
    {qs : List (Pos n)} (walk : Walk β (h.board β) β qs id β) :
    ShortestClosed β (h.board β) qs ↔
      ∃ x, eval l x=true ∧ qs.length=h.price x ∧
        (∀ y, eval l y=true → h.price x ≤ h.price y) ∧
        BothEnds β qs (x z) ∧ sideStep (!(x z)) ∉ (β::qs).map emb := by
  constructor
  · intro optimal
    have bounds : ∀ y, eval l y=true → qs.length ≤ h.price y := by
      intro y ok
      obtain ⟨path,legal,len,_⟩ := h.encode l home ok
      exact Nat.le_trans (optimal.2 _ legal) (Nat.le_of_eq len)
    obtain ⟨w,ok⟩ := satisfiable
    have small := Nat.le_trans (bounds w ok) (h.affordable l home ok)
    obtain ⟨x,sat,low,away⟩ := h.decode l home walk small
    have eq := Nat.le_antisymm low (bounds x sat)
    have pos : 0 < qs.length := by
      rw [← eq]
      unfold price Grid.rawCost RootPlan.tip
      have large := h.kit.plan.large
      omega
    exact ⟨x,sat,eq.symm,fun y ok => Nat.le_trans low (bounds y ok),
      walk.both_ends home pos (away eq),away eq⟩
  rintro ⟨x,_,len,best,_⟩
  refine ⟨walk,?_⟩
  intro other legal
  obtain ⟨y,ok,low⟩ := (h.thresholds l home satisfiable other.length).mp
    ⟨other,legal,Nat.le_refl _⟩
  rw [len]
  exact Nat.le_trans (best _ ok) low

#print axioms affordable
#print axioms thresholds
#print axioms best
end TileNet.Frame.Printed
