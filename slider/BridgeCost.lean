-- SPDX-License-Identifier: MIT
import TraceRecover

/-!
开关的精确错配下界。只检查桥与两侧的接触方式，以及几何交口归属。
证明对整条空格轨迹适用，不假定管内路径按环行走，也不假定只过桥一次。
-/
namespace Physical
open TileCharge

-- far m 包括桥和与门相接的一半管。want m 是这一端应当保留的交口。
structure Switches where
  active : Mark → Bool
  pipe : Mark → Nat
  want : Mark → Nat
  far : Mark → Cell → Prop

def Switches.miss (b : Switches) (vs : List Nat) (m : Mark) : Bool :=
  b.active m && decide (b.want m ∉ vs)

def Switches.distance (b : Switches) (vs : List Nat) (ms : List Mark) :=
  flaggedCount (b.miss vs) ms

structure Door (b : Switches) (tube : Pipe) (β : Cell) (m : Mark) : Prop where
  outside : ¬ b.far m β
  bridge : ∀ y, y ∈ m.labels → b.far m y
  inside : ∀ y, b.far m y → tube y = some (b.pipe m)
  cut : ∀ x y, tube x = some (b.pipe m) → ¬ b.far m x → b.far m y → Adj x y →
    y ∈ m.labels ∧ y ≠ m.g

structure Ready (b : Switches) (tube : Pipe) (β : Cell) (ms : List Mark) : Prop where
  door : ∀ m, m ∈ ms → b.active m = true → Door b tube β m
  separate : ∀ m k, m ∈ ms → k ∈ ms → b.active m = true → b.active k = true →
    b.pipe m = b.pipe k → m = k

-- 以顺序记交口，可区分四条平行边的两个端点。只向实际贴到远半管的四臂交口查验来源。
def Guard (b : Switches) (ms : List Mark) (g : Junction.Net) (z : Zone) :=
  ∀ m, m ∈ ms → b.active m = true → ∀ v, z.arms = g.legs v → z.arms.length = 4 →
    ∀ x, x ∈ z.sites → ∀ y, b.far m y → Adj x y → v = b.want m

variable {n : Nat} {β p r : Pos n} {A B : Board n} {qs : List (Pos n)}
  {b : Switches} {tube : Pipe} {g : Junction.Net} {m : Mark} {ms : List Mark}

theorem Walk.cross_door (h : Walk β A p qs B r) (door : Door b tube (emb β) m)
    (sep : Separated tube) (out : ¬ b.far m (emb p))
    (first : FirstIn m.labels m.g ((p :: qs).map emb)) :
    ∃ x, x ∈ (p :: qs).map emb ∧ tube x = none ∧ ∃ y, b.far m y ∧ Adj x y := by
  induction h with
  | @stop _ p _ =>
    have nothere : emb p ∉ m.labels := fun hp => out (door.bridge _ hp)
    simp [FirstIn, nothere] at first
  | @step _ _ p q _ qs _ e _ ih =>
    have nothere : emb p ∉ m.labels := fun hp => out (door.bridge _ hp)
    simp only [List.map_cons, FirstIn, if_neg nothere] at first
    by_cases entered : b.far m (emb q)
    · refine ⟨emb p,by simp,?_,emb q,entered,e⟩
      cases eq : tube (emb p) with
      | none => rfl
      | some i =>
        have id := sep _ _ _ _ eq (door.inside _ entered) e
        have wrong := door.cut _ _ (eq.trans (congrArg some id)) out entered e
        rw [if_pos wrong.1] at first
        exact False.elim (wrong.2 first)
    obtain ⟨x,hx,ext,hit⟩ := ih entered first
    exact ⟨x,List.mem_cons.mpr (.inr hx),ext,hit⟩

theorem Walk.external_door (h : Walk β B p qs id β) (door : Door b tube (emb β) m)
    (sep : Separated tube) (first : FirstIn m.labels m.g ((p :: qs).map emb).reverse) :
    ∃ x, x ∈ (p :: qs).map emb ∧ tube x = none ∧ ∃ y, b.far m y ∧ Adj x y := by
  obtain ⟨path,rev,vis,_⟩ := h.reverse
  have hv : (β :: path).map emb = ((p :: qs).map emb).reverse := by
    rw [vis,List.reverse_map]
  obtain ⟨x,hx,ext,hit⟩ := rev.cross_door door sep door.outside (by rwa [hv])
  rw [hv,mem_rev] at hx
  exact ⟨x,hx,ext,hit⟩


variable {u : Junction.Tubes} {vs : List Nat} {cs rest : Junction.Gaps} {rate W : Nat}

theorem origin (pick : Junction.Extract g rate u cs vs rest)
    {c : Junction.Gap} (hc : c ∈ cs) :
    c ∈ rest ∨ ∃ v, v ∈ vs ∧ c.arms = g.legs v ∧ c.arms.length = 4 := by
  induction pick with
  | stop => exact .inl hc
  | @add _ _ a _ v vs _ _ split _ _ legs len _ _ _ ih =>
    rcases (split c).mp hc with eq | old
    · subst c
      exact .inr ⟨v,by simp,legs,len⟩
    rcases ih old with r | ⟨w,mem,eq,num⟩
    · exact .inl r
    exact .inr ⟨w,by simp [mem],eq,num⟩

theorem leftover (pick : Junction.Extract g rate u cs vs rest)
    {c : Junction.Gap} (hc : c ∈ rest) : c ∈ cs := by
  induction pick with
  | stop => exact hc
  | add _ split _ _ _ _ _ _ _ ih => exact (split c).mpr (.inr (ih hc))

theorem one_pipe (pick : Junction.Extract g rate u cs vs rest)
    (prices : ∀ c, c ∈ cs → Junction.rated g rate W c)
    (scale : 3*(W+1) ≤ rate) (small : Junction.charge rest ≤ W)
    {c : Junction.Gap} (hc : c ∈ rest) : 0 < c.size ∧ c.arms.length ≤ 1 := by
  have pay := prices c (leftover pick hc)
  refine ⟨pay.1,?_⟩
  by_cases few : c.arms.length ≤ 1
  · exact few
  obtain ⟨others,_,tot,_⟩ := Junction.take_one hc
  rcases pay.2 (by omega) with ⟨_,_,_,cost⟩ | high
  · omega
  have flat : 3*(W+1) ≤ 3*c.size := Nat.le_trans (Nat.le_add_left _ _) high
  omega

-- 若桥首次由门进入，且所抽树没有选择这一端，则必有一个未用于接入的分量贴到该管。
theorem Walk.needs_rest (h : Walk β B p qs id β)
    (ready : Ready b tube (emb β) ms) (sep : Separated tube)
    {s : List Cell} {zs : List Zone}
    (spec : ∀ x, x ∈ s ↔ x ∈ (p :: qs).map emb ∧ tube x = none)
    (div : Division tube s zs) (guard : ∀ z, z ∈ zs → Guard b ms g z)
    (pick : Junction.Extract g rate u (zs.map Zone.gap) vs rest)
    (hm : m ∈ ms) (miss : b.miss vs m = true)
    (first : FirstIn m.labels m.g ((p :: qs).map emb).reverse) :
    ∃ c, c ∈ rest ∧ b.pipe m ∈ c.arms := by
  simp [Switches.miss] at miss
  have door := ready.door m hm miss.1
  obtain ⟨x,hx,ext,y,far,edge⟩ := h.external_door door sep first
  obtain ⟨z,mem,hz⟩ := (div.cover x).mp ((spec x).mpr ⟨hx,ext⟩)
  have touching : b.pipe m ∈ z.arms :=
    (div.arms z mem _).mpr ⟨x,hz,y,edge,door.inside _ far⟩
  rcases origin pick (List.mem_map.mpr ⟨z,mem,rfl⟩) with unpaid | ⟨v,used,legs,four⟩
  · exact ⟨z.gap,unpaid,touching⟩
  have eq := guard z mem m hm miss.1 v legs four x hz y far edge
  exact False.elim (miss.2 (eq ▸ used))

#print axioms Walk.external_door
#print axioms Walk.needs_rest
#print axioms one_pipe


theorem peel (s t : List Cell) (h : Unique (s ++ t)) : Unique s ∧ Unique t := by
  induction s with
  | nil => exact ⟨trivial,h⟩
  | cons i s ih =>
    simp only [List.cons_append,Unique] at h
    obtain ⟨us,ut⟩ := ih h.2
    exact ⟨⟨fun hi => h.1 ((append_mem _ _ _).mpr (.inl hi)),us⟩,ut⟩

theorem covered {k : Mark} {xs : List Mark} (hk : k ∈ xs) : k.a ∈ coverList xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [coverList, append_mem]
    rcases List.mem_cons.mp hk with eq | old
    · subst x
      exact .inl (by simp [Mark.labels])
    exact .inr (ih old)

theorem arm_eq {i j : Nat} {a : Junction.Tubes} (one : a.length ≤ 1)
    (hi : i ∈ a) (hj : j ∈ a) : i = j := by
  cases a with
  | nil => contradiction
  | cons x xs =>
    cases xs with
    | nil =>
      simp at hi hj
      exact hi.trans hj.symm
    | cons => simp at one

-- 不同开关不能共用同一个剩余分量。每次从剩余表中删除已认领的一项。
theorem distinct_costs (bad : Mark → Bool)
    (unique : Unique (coverList ms))
    (distinct : ∀ m k, m ∈ ms → k ∈ ms → b.miss vs m = true → b.miss vs k = true →
      b.pipe m = b.pipe k → m = k)
    (small : ∀ c, c ∈ rest → 0 < Junction.Gap.size c ∧ c.arms.length ≤ 1)
    (source : ∀ m, m ∈ ms → b.miss vs m = true → bad m ≠ true →
      ∃ c, c ∈ rest ∧ b.pipe m ∈ c.arms) :
    b.distance vs ms ≤ Junction.charge rest + flaggedCount bad ms := by
  unfold Switches.distance
  induction ms generalizing rest with
  | nil => simp [flaggedCount]
  | cons m ms ih =>
    have tail := (peel m.labels (coverList ms) unique).2
    have no : m ∉ ms := by
      intro hm
      have h : m.a ∉ m.b :: m.d :: m.g :: coverList ms := unique.1
      exact h (by simp [covered hm])
    have apart := fun x y (hx : x ∈ ms) (hy : y ∈ ms) =>
      distinct x y (List.mem_cons.mpr (.inr hx)) (List.mem_cons.mpr (.inr hy))
    have simple := ih tail apart small
      (fun k hk => source k (List.mem_cons.mpr (.inr hk)))
    rw [flaggedCount, flaggedCount]
    by_cases hm : b.miss vs m = true
    · rw [if_pos hm]
      by_cases charged : bad m = true
      · rw [if_pos charged]
        omega
      rw [if_neg charged]
      obtain ⟨c,mem,arm⟩ := source m (by simp) hm charged
      obtain ⟨r,_,sum,part⟩ := Junction.take_one mem
      have fee := small c mem
      have sm := fun x (hx : x ∈ r) => small x ((part x).mpr (.inr hx))
      have step := ih tail apart sm
      have use : ∀ k, k ∈ ms → b.miss vs k = true → bad k ≠ true →
          ∃ d, d ∈ r ∧ b.pipe k ∈ d.arms := by
        intro k hk mk ok
        obtain ⟨d,hd,dk⟩ := source k (by simp [hk]) mk ok
        rcases (part d).mp hd with eq | old
        · subst d
          have eqk := distinct m k (by simp) (by simp [hk]) hm mk (arm_eq fee.2 arm dk)
          exact False.elim (no (eqk.symm ▸ hk))
        exact ⟨d,old,dk⟩
      have lower := step use
      omega
    · rw [if_neg hm]
      omega

#print axioms distinct_costs


variable {root : Mark} {rs : List Ring} {D t : Nat}

theorem Walk.hamming (h : Walk β B p qs id β)
    (plan : Plan β B root ms rs tube u) (ready : Ready b tube (emb β) ms)
    (scale : 3*(W+1)+6 ≤ 4*D) (num : u.length = 3*t)
    (geom : Geometry tube g D ((16*D-9)*t+W) (Guard b ms g))
    (budget : qs.length ≤ base ms rs + 2*((16*D-9)*t+W)) :
    ∃ vs, Junction.Tree g u vs ∧ vs.length = t ∧
      base ms rs + 2*((16*D-9)*t + Junction.toll g vs + b.distance vs ms) ≤ qs.length := by
  let good := fun m : Mark => FirstIn m.labels m.g ((p :: qs).map emb).reverse
  let bad := fun m : Mark => @decide (¬ good m) (Classical.propDecidable _)
  have flagged : ∀ m, m ∈ ms → bad m = true →
      ¬ FirstIn m.labels m.g ((p :: qs).map emb).reverse := by
    intro m _ hb
    exact @of_decide_eq_true _ (Classical.propDecidable _) hb
  obtain ⟨s,zs,vs,rest,_,spec,div,prices,pick,tree,count,low⟩ :=
    h.recover plan scale num geom bad flagged budget
  have charge : Junction.charge rest ≤ W := by omega
  have scale' : 3*(W+1) ≤ 16*D-9 := by omega
  have pay : ∀ c, c ∈ zs.map Zone.gap → Junction.rated g (16*D-9) W c := by
    intro c hc
    obtain ⟨z,hz,eq⟩ := List.mem_map.mp hc
    exact eq ▸ (prices z hz).2
  have small := fun c (hc : c ∈ rest) => one_pipe pick pay scale' charge hc
  have distinct : ∀ m k, m ∈ ms → k ∈ ms → b.miss vs m = true → b.miss vs k = true →
      b.pipe m = b.pipe k → m = k := by
    intro m k hm hk mm mk
    simp [Switches.miss] at mm mk
    exact ready.separate m k hm hk mm.1 mk.1
  have all := plan.blocks.distinct
  rw [List.append_nil] at all
  have unique := (peel _ _ (peel _ _ all).1).2
  have witness : ∀ m, m ∈ ms → b.miss vs m = true → bad m ≠ true →
      ∃ c, c ∈ rest ∧ b.pipe m ∈ c.arms := by
    intro m hm mm ok
    have first : good m := by
      apply Classical.byContradiction
      intro wrong
      exact ok (@decide_eq_true _ (Classical.propDecidable _) wrong)
    exact h.needs_rest ready plan.separated spec div (fun z hz => (prices z hz).1)
      pick hm mm first
  have bill := distinct_costs bad unique distinct small witness
  exact ⟨vs,tree,count,by omega⟩

#print axioms Walk.hamming


-- 已知每棵树的上界走法，任意全局最短解必恢复出达到最小值的同一棵树。
theorem Walk.nearest (h : Walk β B p qs id β)
    (short : ∀ path, Walk β B p path id β → qs.length ≤ path.length)
    (plan : Plan β B root ms rs tube u) (ready : Ready b tube (emb β) ms)
    (scale : 3*(W+1)+6 ≤ 4*D) (num : u.length = 3*t)
    (geom : Geometry tube g D ((16*D-9)*t+W) (Guard b ms g))
    (someTree : ∃ ys, Junction.Tree g u ys ∧ Junction.toll g ys + b.distance ys ms ≤ W)
    (routes : ∀ ys, Junction.Tree g u ys → ∃ path, Walk β B p path id β ∧
      path.length = base ms rs + 2*((16*D-9)*t + Junction.toll g ys + b.distance ys ms)) :
    ∃ vs, Junction.Tree g u vs ∧ vs.length = t ∧
      qs.length = base ms rs + 2*((16*D-9)*t + Junction.toll g vs + b.distance vs ms) ∧
      ∀ ys, Junction.Tree g u ys →
        Junction.toll g vs + b.distance vs ms ≤ Junction.toll g ys + b.distance ys ms := by
  have upper : ∀ ys, Junction.Tree g u ys →
      qs.length ≤ base ms rs + 2*((16*D-9)*t + Junction.toll g ys + b.distance ys ms) := by
    intro ys tree
    obtain ⟨path,real,len⟩ := routes ys tree
    rw [← len]
    exact short path real
  obtain ⟨ys,ty,low⟩ := someTree
  have bound := upper ys ty
  obtain ⟨vs,tr,count,lower⟩ := h.hamming plan ready scale num geom (by omega)
  refine ⟨vs,tr,count,Nat.le_antisymm (upper vs tr) lower,?_⟩
  intro zs tz
  have ub := upper zs tz
  omega

-- 6.1 的坐标核验。局部坐标一律把门化为右下角 c，另一种朝向转半圈。
-- 近侧的突出叶可以碰到桥的下排，远侧的突出叶可碰到桥的上排。
def middle (q : Cell) := 0 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1
def near_side (x : Cell) := x.1 ≤ -1 ∨ (x.1 = 0 ∧ x.2 ≥ 2)
def far_side (y : Cell) := middle y ∨ y.1 ≥ 2 ∨ (y.1 = 1 ∧ y.2 ≤ -1)

theorem diagonal_cut {x y : Cell} (a : near_side x) (b : far_side y) (e : Adj x y) :
    middle y ∧ y ≠ (1,1) := by
  unfold near_side at a
  unfold far_side middle at b
  unfold Adj at e
  constructor
  · unfold middle
    omega
  intro eq
  subst y
  simp only at *
  omega

-- frame 由平移、转动及反射得到。开关以外两半之间无其他接触需要全局绘图给出。
theorem Door.of_frame {β : Cell} (frame : Cell → Cell) (out : ¬ b.far m β)
    (bridge : ∀ y, y ∈ m.labels → b.far m y)
    (inside : ∀ y, b.far m y → tube y = some (b.pipe m))
    (unit : ∀ x y, Adj x y → Adj (frame x) (frame y))
    (cover : ∀ y, middle (frame y) → y ∈ m.labels) (gate : frame m.g = (1,1))
    (locality : ∀ x y, tube x = some (b.pipe m) → ¬ b.far m x → b.far m y → Adj x y →
       near_side (frame x) ∧ far_side (frame y)) :
    Door b tube β m := by
  refine ⟨out,bridge,inside,?_⟩
  intro x y tx nx fy e
  obtain ⟨a,c⟩ := locality x y tx nx fy e
  obtain ⟨mid,wrong⟩ := diagonal_cut a c (unit _ _ e)
  exact ⟨cover _ mid,fun he => wrong ((congrArg frame he).trans gate)⟩

#print axioms Walk.nearest
#print axioms diagonal_cut
#print axioms Door.of_frame

end Physical
