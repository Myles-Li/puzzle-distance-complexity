-- SPDX-License-Identifier: MIT
import TraceZones

/-!
有限盘的实际求解走法 → 逐标签计数 → 不重复外格 → 切割 → 交口恢复。
输入仅含静态排布与实际走法。Geometry 中的局部坐标见证由画图构造另证。
-/
namespace Physical
open TileCharge
variable {n : Nat}

theorem Walk.last {β p r : Pos n} {A B : Board n} {qs : List (Pos n)}
    (h : Walk β A p qs B r) : r ∈ p :: qs := by
  induction h with
  | stop => simp
  | step _ _ _ ih => exact List.mem_cons.mpr (.inr ih)

structure Plan (β : Pos n) (B : Board n) (r : Mark) (ms : List Mark) (rs : List Ring)
    (tube : Pipe) (u : Junction.Tubes) : Prop where
  blocks : Layout β B r ms rs []
  charged : ∀ x, x ∈ r.support ++ coverList ms ++ ringLabels rs → tube x ≠ none
  still : ∀ q, tube (emb q) = none → B q = q
  root : ∃ k, tube (emb β) = some k ∧ k ∉ u
  changed : ∀ i, i ∈ u → ∃ q, tube (emb q) = some i ∧ B q ≠ q
  separated : Separated tube
  distinct : Junction.distinct u

variable {β p : Pos n} {B : Board n} {qs : List (Pos n)}
  {r : Mark} {ms : List Mark} {rs : List Ring} {tube : Pipe} {u : Junction.Tubes}
  {g : Junction.Net} {D W t : Nat}

theorem Plan.enlarge (plan : Plan β B r ms rs tube u) {s : List Cell}
    (spec : ∀ x, x ∈ s ↔ x ∈ (p :: qs).map emb ∧ tube x = none)
    (us : Unique s) : Layout β B r ms rs s := by
  have b := plan.blocks
  refine ⟨b.root,b.start,b.squares,b.rings,?_,?_⟩
  · intro i hi
    obtain ⟨iv,io⟩ := (spec i).mp hi
    obtain ⟨k, hk, _⟩ := plan.root
    constructor
    · intro he
      rw [he, hk] at io
      contradiction
    obtain ⟨q,_,eq⟩ := List.mem_map.mp iv
    subst i
    exact ⟨q,rfl, by rw [plan.still q io]⟩
  · have hu := b.distinct
    rw [List.append_nil] at hu
    exact unique_append _ _ hu us (fun i h h' => plan.charged i h ((spec i).mp h').2)

theorem Plan.link (plan : Plan β B r ms rs tube u) (h : Walk β B p qs id β)
    {s : List Cell} {zs : List Zone}
    (spec : ∀ x, x ∈ s ↔ x ∈ (p :: qs).map emb ∧ tube x = none) (d : Division tube s zs) :
    Junction.linked u (zs.map Zone.gap) := by
  apply d.linked plan.separated spec h.connected
  · exact ⟨emb β,List.mem_map.mpr ⟨β,h.last,rfl⟩,plan.root⟩
  intro i hi
  obtain ⟨q,qt,move⟩ := plan.changed i hi
  have hit := h.changed (i := q) (Ne.symm move)
  exact ⟨emb q,List.mem_map.mpr ⟨q,hit,rfl⟩,qt⟩

-- 保留分量表及未用的分量，允许后续对开关的入门方向作独立核对。
theorem Walk.recover {tag : Zone → Prop} (h : Walk β B p qs id β) (plan : Plan β B r ms rs tube u)
    (scale : 3*(W+1)+6 ≤ 4*D) (num : u.length = 3*t)
    (geom : Geometry tube g D ((16*D-9)*t+W) tag)
    (flagged : Mark → Bool)
    (bad : ∀ m, m ∈ ms → flagged m = true →
      ¬ FirstIn m.labels m.g ((p :: qs).map emb).reverse)
    (budget : qs.length ≤ base ms rs + 2*((16*D-9)*t+W)) :
    ∃ s zs vs rest, Unique s ∧ (∀ x, x ∈ s ↔ x ∈ (p :: qs).map emb ∧ tube x = none) ∧
      Division tube s zs ∧ (∀ z, z ∈ zs → tag z ∧ Junction.rated g (16*D-9) W z.gap) ∧
      Junction.Extract g (16*D-9) u (zs.map Zone.gap) vs rest ∧
      Junction.Tree g u vs ∧ vs.length = t ∧
      base ms rs + 2*((16*D-9)*t + Junction.toll g vs + Junction.charge rest +
        flaggedCount flagged ms) ≤ qs.length := by
  obtain ⟨s,us,spec⟩ := select_cells ((p :: qs).map emb) (fun x => tube x = none)
  have pay := h.charge (plan.enlarge spec us) (fun i hi => ((spec i).mp hi).1) flagged bad
  have small : s.length ≤ (16*D-9)*t+W := by omega
  obtain ⟨zs,d,prices⟩ := geom.divide scale us (fun x hx => ((spec x).mp hx).2)
    small s.length (Nat.le_refl _)
  have hp : ∀ c, c ∈ zs.map Zone.gap → Junction.rated g (16*D-9) W c := by
    intro c hc
    obtain ⟨z,hz,eq⟩ := List.mem_map.mp hc
    exact eq ▸ (prices z hz).2
  have scale' : 3*(W+1) ≤ 16*D-9 := by omega
  obtain ⟨vs,rest,pick,tree,count,lower⟩ :=
    Junction.recover (base := base ms rs + 2 * flaggedCount flagged ms) (steps := qs.length)
      scale' num plan.distinct (plan.link h spec d) hp
      (by rw [d.count]; omega) (by omega)
  exact ⟨s,zs,vs,rest,us,spec,d,prices,pick,tree,count,by omega⟩


theorem no_flags (ms : List Mark) : flaggedCount (fun _ => false) ms = 0 := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp [flaggedCount, ih]

theorem Walk.lower (h : Walk β B p qs id β) (plan : Plan β B r ms rs tube u)
    (scale : 3*(W+1)+6 ≤ 4*D) (num : u.length = 3*t)
    (geom : Geometry tube g D ((16*D-9)*t+W))
    {best : Nat} (bd : best ≤ W)
    (opt : ∀ vs, Junction.Tree g u vs → best ≤ Junction.toll g vs) :
    base ms rs + 2*((16*D-9)*t + best) ≤ qs.length := by
  by_cases budget : qs.length ≤ base ms rs + 2*((16*D-9)*t+W)
  · obtain ⟨_,_,vs,_,_,_,_,_,_,tree,_,lower⟩ :=
      h.recover plan scale num geom (fun _ => false) (by simp) budget
    have cost := opt vs tree
    omega
  omega

-- 任何一条达到树下界的实走即可作为全局最优证书。
theorem Walk.optimal (h : Walk β B p qs id β) (plan : Plan β B r ms rs tube u)
    (scale : 3*(W+1)+6 ≤ 4*D) (num : u.length = 3*t)
    (geom : Geometry tube g D ((16*D-9)*t+W))
    {best : Nat} (bd : best ≤ W)
    (opt : ∀ vs, Junction.Tree g u vs → best ≤ Junction.toll g vs)
    (len : qs.length = base ms rs + 2*((16*D-9)*t + best)) :
    Walk β B p qs id β ∧ ∀ path, Walk β B p path id β → qs.length ≤ path.length := by
  refine ⟨h,?_⟩
  intro path real
  rw [len]
  exact real.lower plan scale num geom bd opt

#print axioms Plan.enlarge
#print axioms Plan.link
#print axioms Walk.recover
#print axioms Walk.lower
#print axioms Walk.optimal

end Physical
