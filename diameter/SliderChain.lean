-- SPDX-License-Identifier: MIT
-- 对接下游真实滑步。静态条件只固定图的编号、管号与交口。
-- 从任意短路反读满足赋值时，不要求有构造上界。
import Guard
import RootDirection
namespace Physical
open TileCharge DirectedTRVB

namespace Logic
variable {I G T : Type} [DecidableEq I] [DecidableEq G] [DecidableEq T]
    {d : AIG.Circuit I G} {is : Enum I} {gs : Enum G} {f : ArcNet.Network T}
    {φ : AIG.Vertex I G → T} {p : AIG.Program d is gs f φ}
    {r : RootPlan} {z : I} {i : Bool} {vs : List Nat}
    {k : Nat} {β : Pos k} {B : Board k} {qs : List (Pos k)}

structure Index (r : RootPlan) (p : AIG.Program d is gs f φ) (z : I) : Prop where
  trunk : r.P = DirectedTRVB.P
  caps : r.Q = DirectedTRVB.Q
  other : r.rest = rest (AIG.idsOf p z)
  legs : r.g.legs = (AIG.network p z r.g.weight).legs
  hubs : r.t = count (AIG.idsOf p z)

theorem Index.tree (index : Index r p z) :
    Junction.Tree r.g (r.remaining i) vs ↔
      Junction.Tree (AIG.network p z r.g.weight) (remaining (AIG.idsOf p z) i) vs := by
  rw [RootPlan.remaining,index.caps,index.other]
  exact ⟨fun tr => CutTree.transport tr (fun _ _ => congrFun index.legs _),
    fun tr => CutTree.transport tr (fun _ _ => (congrFun index.legs _).symm)⟩

theorem Index.to_tree (l : AIG.Layers d) (index : Index r p z) {x : I → Bool}
    (sat : AIG.eval l x = true) :
    let vs := AIG.witness l p z r.g.weight x
    Junction.Tree r.g (r.remaining (x z)) vs ∧ vs.length = r.t ∧
      DirectedTRVB.Selected (AIG.idsOf p z) (AIG.markAt φ z) x vs := by
  obtain ⟨⟨tr,len⟩,_,tags⟩ := AIG.witness_ok l p z r.g.weight sat
  exact ⟨index.tree.mpr tr,len.trans index.hubs.symm,tags⟩

theorem route_to_input (l : AIG.Layers d) (index : Index r p z)
    (h : Walk β B β qs id β) (st : RootStatic r β B) (budget : qs.length ≤ r.limit) :
    ∃ x vs, AIG.eval l x = true ∧
      DirectedTRVB.Selected (AIG.idsOf p z) (AIG.markAt φ z) x vs ∧
      Junction.Tree r.g (r.remaining (x z)) vs ∧ vs.length = r.t ∧
      r.cost (x z) vs ≤ qs.length ∧
      (r.cost (x z) vs = qs.length → sideStep (!(x z)) ∉ (β::qs).map emb) := by
  obtain ⟨i,vs,tr,len,lo,side⟩ := h.root_lower st budget
  obtain ⟨sat,hz,tags,_⟩ := AIG.recover l p z (index.tree.mp tr)
  rw [←hz] at tr lo side
  exact ⟨_,vs,sat,tags,tr,len,lo,side⟩

end Logic

namespace Guarded
open Logic
variable {I G T : Type} [DecidableEq I] [DecidableEq G] [DecidableEq T]
    {d : AIG.Circuit I G} {is : Enum I} {gs : Enum G} {f : ArcNet.Network T}
    {φ : AIG.Vertex (Option I) (Option G) → T}
    {p : AIG.Guard.Plan d is gs f φ}
    {r : RootPlan} {k : Nat} {β : Pos k} {B : Board k} {qs : List (Pos k)}

theorem baseline (l : AIG.Layers d) (index : Index r p none) :
    let vs := AIG.witness (AIG.Guard.layers l) p none r.g.weight
      (AIG.Guard.extend true (fun _ => false))
    Junction.Tree r.g (r.remaining true) vs ∧ vs.length = r.t := by
  obtain ⟨tr,len⟩ := AIG.Guard.baseline l p r.g.weight (fun _ => false)
  exact ⟨index.tree.mpr tr,len.trans index.hubs.symm⟩

theorem cheap_tree (l : AIG.Layers d) (index : Index r p none) :
    (∃ x, AIG.eval l x = true) ↔ ∃ vs, Junction.Tree r.g (r.remaining false) vs := by
  rw [AIG.Guard.cheap l p r.g.weight]
  constructor
  · rintro ⟨vs,tr,_⟩
    exact ⟨vs,index.tree.mpr tr⟩
  · rintro ⟨vs,tr⟩
    have ht := index.tree.mp tr
    exact ⟨vs,ht,(AIG.recover (AIG.Guard.layers l) p none ht).2.2.2⟩

theorem cheaper_implies_sat (l : AIG.Layers d) (index : Index r p none)
    (h : Walk β B β qs id β) (st : RootStatic r β B)
    (bias : r.bias = 1) (short : qs.length < r.reference) :
    (∃ x, AIG.eval l x = true) ∧ qs.length + 2 = r.reference ∧
      BothEnds β qs false ∧ sideStep true ∉ (β::qs).map emb := by
  obtain ⟨eq,ends,avoid,vs,tree,_⟩ := h.cheaper st bias short
  exact ⟨(cheap_tree l index).mpr ⟨vs,tree⟩,eq,ends,avoid⟩

theorem zero_fee (r : RootPlan) (noneActive : flaggedCount r.sw.active r.body = 0)
    (vs : List Nat) : r.sw.distance vs r.body = 0 := by
  have hl := charged_flags r vs r.body
  omega

theorem reference_iff (l : AIG.Layers d) (index : Index r p none)
    (h : Walk β B β qs id β) (st : RootStatic r β B)
    (bias : r.bias = 1) (len : qs.length = r.reference)
    (noneActive : flaggedCount r.sw.active r.body = 0) (upper : TreeUpper r β B) :
    ShortestClosed β B qs ↔ ¬∃ x, AIG.eval l x = true := by
  rw [h.reference_optimal st bias len upper,cheap_tree l index]
  constructor
  · rintro no ⟨vs,tree⟩
    exact no ⟨vs,tree,zero_fee r noneActive vs⟩
  · rintro no ⟨vs,tree,_⟩
    exact no ⟨vs,tree⟩

theorem proper_promise (l : AIG.Layers d) (index : Index r p none)
    (h : Walk β B β qs id β) (st : RootStatic r β B)
    (bias : r.bias = 1) (len : qs.length = r.reference) (ends : BothEnds β qs true)
    (noneActive : flaggedCount r.sw.active r.body = 0) (upper : TreeUpper r β B) :
    ProperGeodesics β B qs ∧
      (ShortestClosed β B qs ↔ ¬∃ x, AIG.eval l x = true) ∧
      ((∃ x, AIG.eval l x = true) →
       ∃ alt, ShortestClosed β B alt ∧ alt.length + 2 = qs.length ∧ BothEnds β alt false) := by
  refine ⟨ends.reference_proper st bias len,reference_iff l index h st bias len noneActive upper,?_⟩
  intro sat
  obtain ⟨vs,tree⟩ := (cheap_tree l index).mp sat
  obtain ⟨path,hp,le⟩ := upper false vs tree
  have short : path.length < r.reference := by
    simp [RootPlan.cost,RootPlan.tip,zero_fee r noneActive] at le
    unfold RootPlan.reference
    omega
  obtain ⟨eq,dir,_⟩ := hp.cheaper st bias short
  refine ⟨path,⟨hp,?_⟩,eq.trans len.symm,dir⟩
  intro other hOther
  by_cases less : other.length < r.reference
  · have eq' := (hOther.cheaper st bias less).1
    omega
  omega

#print axioms Logic.route_to_input
#print axioms baseline
#print axioms cheaper_implies_sat
#print axioms proper_promise

end Guarded
end Physical

