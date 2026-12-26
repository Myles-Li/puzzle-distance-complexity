-- SPDX-License-Identifier: MIT
-- 只要求给定真赋值对应的标准树可按静态图铺设。无需给定任何合法滑步或路径长度。
import SliderChain
import OptimalDirection

namespace Physical.Guarded
open Logic TileCharge Upper.Network
variable {I G T : Type} [DecidableEq I] [DecidableEq G] [DecidableEq T]
    {d : AIG.Circuit I G} {is : DirectedTRVB.Enum I} {gs : DirectedTRVB.Enum G}
    {f : ArcNet.Network T} {φ : AIG.Vertex (Option I) (Option G) → T}
    {p : AIG.Guard.Plan d is gs f φ} {r : RootPlan} {k : Nat}
    {β : Pos k} {B : Board k}

def Placed (l : AIG.Layers d) (p : AIG.Guard.Plan d is gs f φ)
    (r : RootPlan) (k : Nat) :=
  ∀ x, AIG.eval (AIG.Guard.layers l) x = true →
    ∃ a : Dual, a.Static r (x none)
      (AIG.witness (AIG.Guard.layers l) p none r.g.weight x) k

theorem placed_of_drawn (l : AIG.Layers d) (index : Index r p none)
    (draw : Dual.Drawn r k) : Placed l p r k := by
  intro x hx
  exact draw _ _ (index.to_tree (AIG.Guard.layers l) hx).1

theorem exact_path (l : AIG.Layers d) (index : Index r p none)
    (st : RootStatic r β B) (cover : Dual.Complete r)
    (ink : Placed l p r k) (bias : r.bias = 1)
    (quiet : flaggedCount r.sw.active r.body = 0)
    (x : Option I → Bool) (sat : AIG.eval (AIG.Guard.layers l) x = true) :
    ∃ qs, Walk β B β qs id β ∧ BothEnds β qs (x none) ∧
      qs.length + (if x none then 0 else 2) = r.reference := by
  have tree := (index.to_tree (AIG.Guard.layers l) sat).1
  obtain ⟨a,layout⟩ := ink x sat
  obtain ⟨qs,h,len,ends⟩ := Dual.exact_route st cover tree layout
  refine ⟨qs,h,ends,?_⟩
  rw [len]
  cases x none <;> simp [RootPlan.cost,RootPlan.tip,RootPlan.reference,
    bias,zero_fee r quiet] <;> omega

theorem chain (l : AIG.Layers d) (index : Index r p none)
    (st : RootStatic r β B) (cover : Dual.Complete r)
    (ink : Placed l p r k) (bias : r.bias = 1)
    (quiet : flaggedCount r.sw.active r.body = 0) :
    ∃ qs, Walk β B β qs id β ∧ BothEnds β qs true ∧ qs.length = r.reference ∧
      ProperGeodesics β B qs ∧ (ShortestClosed β B qs ↔ ¬∃ x, AIG.eval l x = true) ∧
      ((∃ x, AIG.eval l x = true) ↔
        ∃ alt, ShortestClosed β B alt ∧ alt.length + 2 = qs.length ∧ BothEnds β alt false) ∧
      ∀ alt, Walk β B β alt id β → alt.length < qs.length →
        alt.length + 2 = qs.length ∧ BothEnds β alt false ∧ sideStep true ∉ (β::alt).map emb := by
  obtain ⟨qs,h,ends,sz⟩ := exact_path l index st cover ink bias quiet _
    (AIG.Guard.easy l (fun _ => false))
  have len : qs.length = r.reference := sz
  have short (alt : List (Pos k)) (ha : Walk β B β alt id β) (lt : alt.length < qs.length) :
      (∃ x, AIG.eval l x = true) ∧ alt.length + 2 = qs.length ∧
      BothEnds β alt false ∧ sideStep true ∉ (β::alt).map emb := by
    rw [len] at lt ⊢
    exact cheaper_implies_sat l index ha st bias lt
  have gap (sat : ∃ x, AIG.eval l x = true) :
      ∃ alt, ShortestClosed β B alt ∧ alt.length + 2 = qs.length ∧ BothEnds β alt false := by
    obtain ⟨x,ok,h0⟩ := (AIG.Guard.hard l).mpr sat
    obtain ⟨alt,ha,dir,cost⟩ := exact_path l index st cover ink bias quiet x ok
    rw [h0] at dir cost
    have eq : alt.length + 2 = qs.length := cost.trans len.symm
    refine ⟨alt,⟨ha,?_⟩,eq,dir⟩
    intro other legal
    by_cases lt : other.length < qs.length
    · have e := (short _ legal lt).2.1
      omega
    omega
  refine ⟨qs,h,ends,len,BothEnds.reference_proper ends st bias len,?_,⟨gap,?_⟩,
    fun alt ha lt => (short alt ha lt).2⟩
  · constructor
    · intro opt sat
      obtain ⟨alt,ha,eq,_⟩ := gap sat
      have bound := opt.2 alt ha.1
      omega
    · intro no
      refine ⟨h,?_⟩
      intro alt ha
      exact Nat.le_of_not_lt (fun lt => no (short alt ha lt).1)
  · rintro ⟨alt,ha,eq,_⟩
    exact (short alt ha.1 (by omega)).1

#print axioms exact_path
#print axioms chain
end Physical.Guarded

