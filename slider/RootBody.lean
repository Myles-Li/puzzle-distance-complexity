-- SPDX-License-Identifier: MIT
import RootWrong

/-!
普通方块的总费用。每个开关错配要么由自身错门支付，要么占用一个剩余外分量。
非开关方块上的额外一次错门不属于这笔费用。
-/
namespace Physical
open TileCharge
variable {k : Nat} {β : Pos k} {B : Board k} {qs : List (Pos k)}
variable {d : RootPlan} {i : Bool} {s vis : List Cell} {a : Zone}
variable {zs os ss r : Zones} {f : Bool → List Cell} {vs : List Nat}

theorem RootPlan.body_in {m : Mark} (hm : m ∈ d.body) : m ∈ d.marks := by
  simp [RootPlan.marks,hm]

theorem RootStatic.body_unique (st : RootStatic d β B) : Unique (coverList d.body) := by
  have whole := st.unique
  simp only [RootPlan.marks,List.cons_append,List.nil_append,coverList] at whole
  exact (peel _ _ (peel _ _ (peel _ _ (peel _ _ whole).2).2).2).2

-- 将一个错配开关索引到未分给任何端头的单管分量。
theorem Walk.switch_source (h : Walk β B β qs id β) (st : RootStatic d β B)
    (foot : Footprint d ((β::qs).map emb) s)
    (g : Groups d s a zs os [] ss) (recov : Recovery d a os i vs)
    (acc : Accounts d ss f r)
    {m : Mark} (hm : m ∈ d.body) (miss : d.sw.miss vs m = true)
    (first : FirstIn m.labels m.g ((β::qs).map emb).reverse) :
    ∃ c, c ∈ r.map Zone.gap ∧ d.sw.pipe m ∈ c.arms := by
  simp [Switches.miss] at miss
  have gate := st.switches.door _ hm miss.1
  obtain ⟨x,hx,ex,y,far,e⟩ := h.external_door gate st.apart first
  obtain ⟨z,hz,inside⟩ := (g.div.cover x).mp ((foot.spec x).mpr ⟨hx,ex⟩)
  have touch := (g.div.arms z hz _).mpr ⟨x,inside,y,e,gate.inside _ far⟩
  rcases g.split hz with eq | many | small
  · subst z
    rcases recov.choice.only _ touch with main | tail
    · exact False.elim (st.switch_main m hm miss.1 main)
    exact False.elim (st.switch_away m hm miss.1 i tail)
  · obtain ⟨v,hv,legs,four⟩ := recov.full z many
    have ident := (g.main z many).guard m hm miss.1 v legs four x inside y far e
    exact False.elim (miss.2 (ident ▸ hv))
  have other := (acc.rest z).mpr ⟨small,fun j hj =>
    st.switch_away m hm miss.1 j (arm_eq (g.small _ small) touch hj)⟩
  exact ⟨z.gap,List.mem_map.mpr ⟨z,other,rfl⟩,touch⟩

noncomputable def wrongMark (vis : List Cell) (m : Mark) : Bool :=
  @decide (¬ FirstIn m.labels m.g vis.reverse) (Classical.propDecidable _)

noncomputable def badSwitch (d : RootPlan) (vis : List Cell) (m : Mark) : Bool :=
  d.sw.active m && wrongMark vis m

theorem wrong_iff {m : Mark} : wrongMark vis m = true ↔ ¬ FirstIn m.labels m.g vis.reverse :=
  ⟨@of_decide_eq_true _ (Classical.propDecidable _),@decide_eq_true _ (Classical.propDecidable _)⟩

theorem Walk.mismatch_cost (h : Walk β B β qs id β) (st : RootStatic d β B)
    (foot : Footprint d ((β::qs).map emb) s)
    (g : Groups d s a zs os [] ss) (recov : Recovery d a os i vs)
    (acc : Accounts d ss f r) :
    d.sw.distance vs d.body ≤ money r + flaggedCount (badSwitch d ((β::qs).map emb)) d.body := by
  refine distinct_costs _ st.body_unique ?_ ?_ ?_
  · intro m t hm ht mm mt
    simp [Switches.miss] at mm mt
    exact st.switches.separate m t hm ht mm.1 mt.1
  · intro c hc
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hc
    have small := ((acc.rest _).mp hz).1
    have mem : z ∈ a::zs := List.mem_cons.mpr (.inr (g.passive small))
    exact ⟨(g.conn _ mem).positive,g.small _ small⟩
  intro m hm miss clean
  apply h.switch_source st foot g recov acc hm miss
  apply Classical.byContradiction
  intro wrong
  simp [Switches.miss] at miss
  apply clean
  unfold badSwitch
  rw [miss.1,wrong_iff.mpr wrong]
  rfl

theorem count_wrong (d : RootPlan) (vis : List Cell) (ms : List Mark) :
    flaggedCount (badSwitch d vis) ms ≤ flaggedCount (wrongMark vis) ms ∧
    ((∃ m, m ∈ ms ∧ d.sw.active m = false ∧ ¬ FirstIn m.labels m.g vis.reverse) →
      flaggedCount (badSwitch d vis) ms < flaggedCount (wrongMark vis) ms) := by
  induction ms with
  | nil => simp [flaggedCount]
  | cons m ms ih =>
    have step : (if badSwitch d vis m then 1 else 0 : Nat) ≤
        (if wrongMark vis m then 1 else 0) := by
      cases h : d.sw.active m <;> simp [badSwitch,h]
    rw [flaggedCount,flaggedCount]
    constructor
    · exact Nat.add_le_add step ih.1
    rintro ⟨n,hn,off,bad⟩
    rcases List.mem_cons.mp hn with eq | old
    · subst n
      have sw : badSwitch d vis m = false := by simp [badSwitch,off]
      rw [if_neg (by rw [sw]; decide),if_pos (wrong_iff.mpr bad)]
      omega
    exact Nat.add_lt_add_of_le_of_lt step (ih.2 ⟨n,old,off,bad⟩)

def BodyCost (d : RootPlan) (xs : List Cell) (r : Zones) :=
  bill (coverList d.body) xs + 2*money r

def BodyNeed (d : RootPlan) (vs : List Nat) :=
  6*d.body.length + 2*d.sw.distance vs d.body

theorem Walk.body_charge (h : Walk β B β qs id β) (st : RootStatic d β B)
    (foot : Footprint d ((β::qs).map emb) s)
    (g : Groups d s a zs os [] ss) (recov : Recovery d a os i vs)
    (acc : Accounts d ss f r) :
    BodyNeed d vs ≤ BodyCost d (names B β qs).reverse r ∧
    (Squeezed d a i → BodyNeed d vs + 2 ≤ BodyCost d (names B β qs).reverse r) := by
  obtain ⟨c,run,mirror,trace⟩ := h.from_solved
  have pay := run.sixes_extra d.body
    (fun m hm => st.mark mirror m (RootPlan.body_in hm)) (wrongMark ((β::qs).map emb))
    (fun _ _ wrong => by rw [trace]; exact wrong_iff.mp wrong)
  have dist := h.mismatch_cost st foot g recov acc
  obtain ⟨le,lt⟩ := count_wrong d ((β::qs).map emb) d.body
  unfold BodyCost BodyNeed
  constructor
  · omega
  intro squeeze
  have strict := lt (h.wrong_side st foot g recov acc squeeze)
  omega

#print axioms Walk.switch_source
#print axioms Walk.mismatch_cost
#print axioms Walk.body_charge

end Physical
