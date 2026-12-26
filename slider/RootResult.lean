-- SPDX-License-Identifier: MIT
import RootPayment

/-!
双端头下界总定理。从任意合法滑步按实际轨迹计费；取等路线全程回避反侧角邻格。
对于首步、末步和真子路径的后果，只需再使用方向与拼接引理。
-/
namespace Physical
open TileCharge
variable {k : Nat} {β : Pos k} {B : Board k} {qs : List (Pos k)}
variable {d : RootPlan} {i : Bool} {s vis xs : List Cell} {a : Zone}
variable {zs os ss r : Zones} {f : Bool → List Cell} {vs : List Nat}

theorem RootStatic.side_free (st : RootStatic d β B) (i : Bool) :
    d.tube (sideStep i) = none := by
  cases eq : d.tube (sideStep i) with
  | none => rfl
  | some j =>
    have unit : MD corner0 (sideStep i) = 1 ∧ MD (sideStep i) corner0 = 1 := by
      cases i <;> decide
    have corner := st.corner _ _ eq (by omega)
    have far := st.from_origin corner eq
    have := d.large
    omega

theorem Groups.tight (g : Groups d s a zs os [] ss)
    (st : RootStatic d β B) (foot : Footprint d vis s)
    (choice : Selected d a i) (hit : d.star i ∈ a.sites)
    (bound : a.sites.length+1 ≤ d.tip i + d.depth) :
    sideStep (!i) ∉ vis := by
  intro hv
  have ext := (foot.spec _).mpr ⟨hv,st.side_free _⟩
  have e : Adj corner0 (sideStep (!i)) := by cases i <;> unfold Adj <;> decide
  have other := g.div.closed a (by simp) _ g.first _ ext e
  obtain ⟨⟨u,v⟩,mem,px,py⟩ := g.trunk st choice
  have pos : 0 < u ∧ 0 < v := by
    simp only at px py
    unfold RootPlan.depth at px py
    have := d.large
    omega
  have tall : 0 < (d.tip i : Int) - 1 := by
    have := d.tip_lo i
    have sc := d.large
    omega
  cases i with
  | false =>
    have excess := four_sectors (X := (d.tip false : Int)-1) (Y := (d.depth : Int)-1)
      g.root_conn g.first hit other mem tall (by decide) pos.1 pos.2
      (.inl (Int.le_refl _)) (.inr (by simp only at py; omega))
    omega
  | true =>
    have excess := four_sectors (X := (d.depth : Int)-1) (Y := (d.tip true : Int)-1)
      g.root_conn g.first other hit mem (by decide) tall pos.1 pos.2
      (.inr (by simp only at px; omega)) (.inl (Int.le_refl _))
    omega

theorem RootPlan.cover_bill (d : RootPlan) (xs : List Cell) :
    bill (coverList d.marks) xs =
      bill (d.head false).U.labels xs + (bill (d.head false).N.labels xs +
      (bill (d.head true).U.labels xs + (bill (d.head true).N.labels xs +
      bill (coverList d.body) xs))) := by
  simp only [RootPlan.marks,List.cons_append,List.nil_append,coverList,bill_append]
  rfl

theorem RootPlan.expanded (d : RootPlan) (i : Bool) (vs : List Nat) :
    d.cost i vs = BodyNeed d vs + 24 + 2*(d.fixed + d.depth + d.tip i) := by
  simp only [RootPlan.cost,RootPlan.base,RootPlan.marks,List.length_append,List.length_cons,
    List.length_nil,BodyNeed]
  omega

theorem Walk.split_bill (h : Walk β B β qs id β) (st : RootStatic d β B)
    (foot : Footprint d ((β::qs).map emb) s) (g : Groups d s a zs os [] ss)
    (acc : Accounts d ss f r) (i : Bool) :
    BodyCost d (names B β qs).reverse r + TipCost d (names B β qs).reverse f i +
      TipCost d (names B β qs).reverse f (!i) + 2*(a.sites.length + money os) ≤
      qs.length + 2 := by
  have whole := h.full_bill st foot
  rw [RootPlan.cover_bill] at whole
  have sum := g.cost
  rw [acc.cost] at sum
  unfold BodyCost TipCost
  cases i <;> simp only [Bool.not_true,Bool.not_false] <;> omega

theorem Walk.root_estimate (h : Walk β B β qs id β) (st : RootStatic d β B)
    (foot : Footprint d ((β::qs).map emb) s) (g : Groups d s a zs os [] ss)
    (recov : Recovery d a os i vs) (acc : Accounts d ss f r) :
    d.cost i vs ≤ qs.length ∧
      (d.cost i vs = qs.length → sideStep (!i) ∉ (β::qs).map emb) := by
  have spent := h.split_bill st foot g acc i
  have fixed := recov.fixed
  have tip := h.large_tip st foot g acc (g.unselected st recov.choice)
  obtain ⟨body,wrong⟩ := h.body_charge st foot g recov acc
  rw [RootPlan.expanded]
  by_cases attached : Attaches d a i
  · have len := g.close_length st recov.choice attached
    obtain ⟨low,hit⟩ := h.small_tip st foot g acc i
    constructor
    · omega
    intro exact_fee
    exact g.tight st foot recov.choice (hit (by omega)) (by omega)
  have more := h.large_tip st foot g acc attached
  by_cases squeeze : Squeezed d a i
  · have len := g.floor st recov.choice
    have extra := wrong squeeze
    exact ⟨by omega,fun eq => False.elim (by omega)⟩
  have len := g.middle_length st recov.choice squeeze
  exact ⟨by omega,fun eq => False.elim (by omega)⟩

-- 唯一对外的路径前提是有限方盘的合法滑步关系及其总长度上界。
theorem Walk.root_lower (h : Walk β B β qs id β) (static : RootStatic d β B)
    (budget : qs.length ≤ d.limit) :
    ∃ i vs, Junction.Tree d.g (d.remaining i) vs ∧ vs.length = d.t ∧
      d.cost i vs ≤ qs.length ∧ (d.cost i vs = qs.length → sideStep (!i) ∉ (β::qs).map emb) := by
  obtain ⟨s,a,zs,os,ss,i,vs,foot,g,recov⟩ := h.recovery static budget
  obtain ⟨f,r,acc⟩ := g.allocate static
  exact ⟨i,vs,recov.tree,recov.count,h.root_estimate static foot g recov acc⟩

#print axioms Groups.tight
#print axioms Walk.split_bill
#print axioms Walk.root_estimate
#print axioms Walk.root_lower

end Physical
