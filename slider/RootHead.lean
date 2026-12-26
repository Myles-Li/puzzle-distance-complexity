-- SPDX-License-Identifier: MIT
import RootBody

/-!
双向端头的门与邻接。交换坐标直接处理第二个端头，不要求整个盘面具有旋转对称。
-/
namespace Physical
open TileCharge
variable {d : RootPlan} {i : Bool} {x y : Cell}

theorem HeadStatic.channel (cap : HeadStatic d i) :
    Channel (d.head i).U (d.head i).N := by
  constructor
  · intro p up np
    rw [← (d.head i).U.cover] at up
    rw [← (d.head i).N.cover] at np
    cases i <;> simp [Inside,Mark.rect,cap.ub,cap.nb,coord] at up np <;> omega
  · intro w nw p q up uq aw bw
    rw [← (d.head i).N.cover] at nw
    rw [← (d.head i).U.cover] at up uq
    cases i <;> simp [Inside,Mark.rect,cap.ub,cap.nb,coord,Adj] at nw up uq aw bw <;>
      apply Prod.ext <;> omega
  · intro w nw p up aw
    have np : p ≠ (d.head i).U.g := by
      rw [← (d.head i).N.cover] at nw
      intro eq
      rw [eq,cap.corner] at aw
      cases i <;> simp [Inside,Mark.rect,cap.nb,coord,Adj] at nw aw <;> omega
    simpa [Mark.support] using (d.head i).U.support_inside (((d.head i).U.cover p).mpr up) np

theorem HeadStatic.approach (cap : HeadStatic d i)
    (legal : 0 ≤ across i x) (out : x ∉ (d.head i).U.labels)
    (e : Adj x (d.head i).U.g) : x = d.star i := by
  rw [← (d.head i).U.cover] at out
  rw [cap.corner] at e
  cases i <;> simp [Inside,Mark.rect,cap.ub,coord,Adj,across] at out e legal <;>
    apply Prod.ext <;> simp [RootPlan.star,coord] <;> omega

theorem HeadStatic.limit (cap : HeadStatic d i) (hy : y ∈ (d.head i).U.labels)
    (e : Adj x y) : (d.tip i : Int) - 1 ≤ along i x := by
  rw [← (d.head i).U.cover] at hy
  cases i <;> simp [Inside,Mark.rect,cap.ub,coord,Adj,along] at hy e ⊢ <;> omega

theorem HeadStatic.rim (cap : HeadStatic d i) :
    d.star i ∉ (d.head i).U.labels ∧ d.star i ∉ (d.head i).N.labels ∧
      Adj (d.star i) (d.head i).U.g ∧ d.tube (d.star i) = none := by
  have u : d.star i ∉ (d.head i).U.labels := by
    rw [← (d.head i).U.cover]
    cases i <;> simp [Inside,Mark.rect,cap.ub,coord,RootPlan.star] <;> omega
  have n : d.star i ∉ (d.head i).N.labels := by
    rw [← (d.head i).N.cover]
    cases i <;> simp [Inside,Mark.rect,cap.nb,coord,RootPlan.star] <;> omega
  have e : Adj (d.star i) (d.head i).U.g := by
    rw [cap.corner]
    cases i <;> simp [RootPlan.star,coord,Adj] <;> omega
  exact ⟨u,n,e,cap.near _ _ u n (by simp [Mark.labels]) e⟩

theorem RootPlan.far_star (d : RootPlan) (i : Bool) : corner0 ≠ d.star i := by
  have := d.tip_lo i
  have sc := d.large
  cases i <;> simp [RootPlan.star,coord,corner0] <;> omega

theorem RootPlan.in_caps (d : RootPlan) (i : Bool) :
    (d.head i).U ∈ d.marks ∧ (d.head i).N ∈ d.marks := by
  cases i <;> simp [RootPlan.marks]

variable {b : Cell} {a c : Arr} {xs : List Cell} {u : Mark} {star : Cell}

-- 只需门的唯一可行前驱，即使额外从别处多次出入，本引理仍适用。
theorem before_star (h : Run b a xs c) (out : a b ∉ u.labels)
    (forced : ∀ x, x ∈ visits b a xs → x ∉ u.labels → Adj x u.g → x = star)
    (first : FirstIn u.labels u.g (visits b a xs)) :
    a b = star ∨ ∃ x, x ∈ visits b a xs ∧ star ∈ visits b a xs ∧
      x ∉ u.labels ∧ Adj x star := by
  induction h with
  | nil => simp [visits,FirstIn,out] at first
  | @cons a _ t xs _ e _ ih =>
    have step : slide b t a b = a t := by simp [slide]
    have next : ∀ x, x ∈ visits b (slide b t a) xs → x ∉ u.labels → Adj x u.g → x = star :=
      fun x hx => forced x (by rw [visits]; exact List.mem_cons.mpr (.inr hx))
    rw [visits, FirstIn, if_neg out] at first
    by_cases entered : slide b t a b ∈ u.labels
    · have here := first.head entered
      rw [step] at here
      rw [here] at e
      exact .inl (forced _ (visit_head _ _ _) out e)
    rcases ih entered next first with near | ⟨x,hx,hs,ux,adj⟩
    · have seen := visit_head b (slide b t a) xs
      rw [near] at seen
      rw [step] at near
      rw [near] at e
      exact .inr ⟨a b,visit_head _ _ _,by rw [visits]; exact List.mem_cons.mpr (.inr seen),out,e⟩
    rw [visits]
    exact .inr ⟨x,List.mem_cons.mpr (.inr hx),List.mem_cons.mpr (.inr hs),ux,adj⟩

variable {k : Nat} {β : Pos k} {B : Board k} {qs : List (Pos k)}

theorem Walk.stars (h : Walk β B β qs id β) (st : RootStatic d β B)
    (cheap : bill (d.head i).U.labels (names B β qs).reverse ≤ 6) :
    ∃ x, x ∈ (β::qs).map emb ∧ d.star i ∈ (β::qs).map emb ∧
      x ∉ (d.head i).U.labels ∧ Adj x (d.star i) := by
  obtain ⟨c,run,mirror,trace⟩ := h.from_solved
  obtain ⟨out,cyc⟩ := st.mark mirror _ (d.in_caps i).1
  have first := run.gate_first _ out cyc cheap
  have forced : ∀ x, x ∈ visits (emb β) id (names B β qs).reverse →
      x ∉ (d.head i).U.labels → Adj x (d.head i).U.g → x = d.star i := by
    intro x hx
    rw [trace,mem_rev] at hx
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
    exact (st.caps i).approach (by cases i <;> simp [across,emb] <;> omega)
  have initial : id (emb β) ≠ d.star i := by rw [st.home]; exact d.far_star i
  obtain ⟨x,hx,hs,ext,e⟩ := (before_star run out forced first).resolve_left initial
  rw [trace,mem_rev] at hx hs
  exact ⟨x,hx,hs,ext,e⟩

#print axioms HeadStatic.channel
#print axioms HeadStatic.rim
#print axioms Walk.stars

end Physical
