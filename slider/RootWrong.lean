-- SPDX-License-Identifier: MIT
import RootSingles

/-!
若根分量最远只到 e−3，首次踏入所选 Q 必从根分量进入。
第一个被访问的格子落在非开关的 b/f 块，且不是该块的门。
-/
namespace Physical
open TileCharge

variable {k : Nat} {β p z : Pos k} {B A : Board k} {qs : List (Pos k)}

-- before 是进入目标区域前允许停留的格子。假设从这些格子出发，
-- 每一步要么进入目标，要么仍在允许的格子。不预设轨迹的访问顺序。
theorem Walk.first_contact (h : Walk β A p qs B z)
    (before target : Cell → Prop) (initial : before (emb p))
    (dis : ∀ x, before x → ¬ target x)
    (propagate : ∀ x, x ∈ (p::qs).map emb → before x →
      ∀ y, y ∈ (p::qs).map emb → Adj x y → ¬ target y → before y)
    (meet : ∃ x, x ∈ (p::qs).map emb ∧ target x) :
    ∃ x y, x ∈ (p::qs).map emb ∧ before x ∧ Adj x y ∧ target y ∧
      ∀ l g, (∀ x, x ∈ l → target x) → y ∈ l → y ≠ g →
        ¬ FirstIn l g ((p::qs).map emb) := by
  induction h with
  | @stop _ p _ =>
    obtain ⟨x,hx,tx⟩ := meet
    simp at hx
    subst x
    exact False.elim (dis _ initial tx)
  | @step _ _ p q _ qs _ e _ ih =>
    have here : emb p ∈ (p::q::qs).map emb := by simp
    have there : emb q ∈ (p::q::qs).map emb := by simp
    have keep : ∀ x, x ∈ (q::qs).map emb → x ∈ (p::q::qs).map emb :=
      fun _ hx => List.mem_cons.mpr (.inr hx)
    by_cases found : target (emb q)
    · refine ⟨emb p,emb q,here,initial,e,found,?_⟩
      intro l g inside mem diff
      have out : emb p ∉ l := fun hp => dis _ initial (inside _ hp)
      simp [FirstIn,out,mem,diff]
    have start := propagate _ here initial _ there e found
    have sub : ∃ x, x ∈ (q::qs).map emb ∧ target x := by
      obtain ⟨x,hx,tx⟩ := meet
      rcases List.mem_cons.mp hx with eq | tail
      · subst x
        exact False.elim (dis _ initial tx)
      exact ⟨x,tail,tx⟩
    obtain ⟨x,y,hx,pre,edge,ty,no⟩ :=
      ih start (fun x hx b y hy => propagate x (keep _ hx) b y (keep _ hy)) sub
    refine ⟨x,y,keep _ hx,pre,edge,ty,?_⟩
    intro l g inside mem diff
    have out : emb p ∉ l := fun hp => dis _ initial (inside _ hp)
    rw [List.map_cons,FirstIn,if_neg out]
    exact no l g inside mem diff

variable {d : RootPlan} {i : Bool} {s vis : List Cell} {a : Zone}
variable {zs os ss r : Zones} {f : Bool → List Cell} {vs : List Nat}

def Squeezed (d : RootPlan) (a : Zone) (i : Bool) :=
  ∀ x, x ∈ a.sites → along i x ≤ (d.tip i : Int)-3

def InactiveWrong (d : RootPlan) (vis : List Cell) :=
  ∃ m, m ∈ d.body ∧ d.sw.active m = false ∧ ¬ FirstIn m.labels m.g vis.reverse

theorem Accounts.precedes (acc : Accounts d ss f r) (g : Groups d s a zs os [] ss)
    (foot : Footprint d vis s) {x y : Cell} (hx : x ∈ vis)
    (out : d.tube x ≠ some (d.Q i)) (prev : x ∉ f i) (edge : Adj x y) : y ∉ f i := by
  intro dead
  cases t : d.tube x with
  | none =>
    have ext := (foot.spec x).mpr ⟨hx,t⟩
    exact prev (acc.closed g dead ext (Junction.Adj.symm edge))
  | some j =>
    have eq := acc.only g dead t (Junction.Adj.symm edge)
    exact out (t.trans (congrArg some eq))

theorem Walk.wrong_side (h : Walk β B β qs id β) (st : RootStatic d β B)
    (foot : Footprint d ((β::qs).map emb) s)
    (g : Groups d s a zs os [] ss) (recov : Recovery d a os i vs)
    (acc : Accounts d ss f r) (short : Squeezed d a i) :
    InactiveWrong d ((β::qs).map emb) := by
  obtain ⟨rs,rev,hv,_⟩ := h.reverse
  have trace : (β::rs).map emb = ((β::qs).map emb).reverse := by
    rw [hv,List.reverse_map]
  have same : ∀ x, x ∈ (β::rs).map emb ↔ x ∈ (β::qs).map emb := by
    intro x
    rw [trace,mem_rev]
  let target := fun x => d.tube x = some (d.Q i)
  let pre := fun x => ¬ target x ∧ x ∉ f i
  have start : pre (emb β) := by
    rw [st.home]
    exact ⟨by simp [target,st.free],acc.no_root g⟩
  have init : ∃ x, x ∈ (β::rs).map emb ∧ target x := by
    have exists_id : d.Q i ∈ d.ids := by cases i <;> simp [RootPlan.ids]
    obtain ⟨x,hx,tx⟩ := foot.meet _ exists_id
    exact ⟨x,(same x).mpr hx,tx⟩
  obtain ⟨x,y,hx,before,e,ty,wrong⟩ :=
    rev.first_contact pre target start (fun _ h => h.1)
      (fun x hx b _ _ edge notyet =>
        ⟨notyet,acc.precedes g foot ((same x).mp hx) b.1 b.2 edge⟩) init
  have ext : d.tube x = none := by
    cases t : d.tube x with
    | none => rfl
    | some j =>
      have eq := st.apart x y j _ t ty e
      exact False.elim (before.1 (t.trans (congrArg some eq)))
  have xp := acc.first_side g recov ((foot.spec x).mpr ⟨(same x).mp hx,ext⟩) ty e before.2
  have corner : d.corner y = true := g.centre x xp y _ e ty
  have limit := short x xp
  have lower := st.lateral (i := i) corner ty
  have edge : along i y = (d.tip i : Int)-2 := by
    cases i <;> simp [along,across,RootPlan.branch,Adj] at limit lower e ⊢ <;> omega
  obtain ⟨m,hm,off,mem,ne,inside⟩ := (st.caps i).edge y corner ty edge
  exact ⟨m,hm,off,trace ▸ wrong _ _ inside mem ne⟩

#print axioms Walk.first_contact
#print axioms Walk.wrong_side

end Physical
