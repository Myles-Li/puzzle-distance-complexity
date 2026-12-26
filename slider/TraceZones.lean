-- SPDX-License-Identifier: MIT
import BoardWalk
import Junction
import Contact

/-!
把实际空格轨迹分成管内格和管外格，证明后者可按连通分量无重复计费。
任意把根管和非空管集分开的割都被某个分量跨越，不要求实际走法按树访问。
-/
namespace Physical
open TileCharge

variable {n : Nat}

theorem Walk.connected {β p r : Pos n} {A B : Board n} {qs : List (Pos n)}
    (h : Walk β A p qs B r) : Junction.Connected ((p :: qs).map emb) := by
  induction h with
  | @stop _ p _ =>
    refine ⟨⟨emb p, by simp⟩, ?_⟩
    rintro F ⟨i, hi, fi⟩ _ j hj
    simp at hi hj
    rwa [hj, ← hi]
  | @step _ _ p q _ _ _ e _ ih =>
    exact ih.add (p := emb q) (by simp) (Junction.Adj.symm e)

-- 任意条件从有重复的轨迹中取出无重复的格集。
theorem select_cells (s : List Cell) (P : Cell → Prop) :
    ∃ t, Unique t ∧ ∀ x, x ∈ t ↔ x ∈ s ∧ P x := by
  induction s with
  | nil => exact ⟨[], trivial, by simp⟩
  | cons p s ih =>
    obtain ⟨t, uniq, spec⟩ := ih
    by_cases pass : P p ∧ p ∉ t
    · refine ⟨p :: t, ⟨pass.2, uniq⟩, ?_⟩
      intro x
      by_cases eq : x = p
      · subst x
        simp [pass.1]
      simp [eq, spec]
    · refine ⟨t, uniq, ?_⟩
      intro x
      rw [List.mem_cons, spec]
      constructor
      · exact fun hx => ⟨Or.inr hx.1, hx.2⟩
      · rintro ⟨hp | hs, px⟩
        · subst x
          by_cases ht : p ∈ t
          · exact (spec p).mp ht
          exact False.elim (pass ⟨px, ht⟩)
        exact ⟨hs, px⟩

def ClosedOn (s : List Cell) (F : Cell → Prop) :=
  ∀ x, x ∈ s → F x → ∀ y, y ∈ s → Adj x y → F y

def Reach (s : List Cell) (p q : Cell) :=
  ∀ F : Cell → Prop, F p → ClosedOn s F → F q

theorem Reach.self (s : List Cell) (p : Cell) : Reach s p p := fun _ hp _ => hp

theorem Reach.close (s : List Cell) (p : Cell) : ClosedOn s (Reach s p) :=
  fun x hx fx y hy e F fp cl => cl x hx (fx F fp cl) y hy e

theorem Reach.back {s : List Cell} {p q : Cell} (h : Reach s p q) : Reach s q p := by
  intro F fq cl
  by_cases fp : F p
  · exact fp
  have : ¬ F q := h (fun x => ¬ F x) fp
    (fun x hx no y hy e fy => no (cl y hy fy x hx (Junction.Adj.symm e)))
  exact False.elim (this fq)

theorem Reach.join {s : List Cell} {p q r : Cell} (h : Reach s p q)
    (h' : Reach s q r) : Reach s p r := fun F fp cl => h' F (h F fp cl) cl

theorem component_connected {s t : List Cell} {p : Cell} (hp : p ∈ s)
    (spec : ∀ x, x ∈ t ↔ x ∈ s ∧ Reach s p x) : Junction.Connected t := by
  have pt : p ∈ t := (spec p).mpr ⟨hp, Reach.self _ _⟩
  refine ⟨⟨p,pt⟩, ?_⟩
  intro F init cl q hq
  obtain ⟨a,ha,fa⟩ := init
  have ar := (spec a).mp ha
  have qr := (spec q).mp hq
  have done := ar.2.back.join qr.2 (fun x => x ∈ t ∧ F x) ⟨ha,fa⟩
  apply And.right (a := q ∈ t)
  apply done
  rintro x hx ⟨xt,fx⟩ y hy e
  have yt := (spec y).mpr ⟨hy, Reach.close s p x hx ((spec x).mp xt).2 y hy e⟩
  exact ⟨yt, cl x xt fx y yt e⟩


theorem split_component {s : List Cell} {p : Cell} (us : Unique s) (hp : p ∈ s) :
    ∃ t r, Unique t ∧ Unique r ∧ Junction.Connected t ∧
      (∀ x, x ∈ s ↔ x ∈ t ∨ x ∈ r) ∧
      (∀ x, x ∈ t → ∀ y, y ∈ r → ¬ Adj x y) ∧ t.length + r.length = s.length := by
  obtain ⟨t,ut,ht⟩ := select_cells s (Reach s p)
  obtain ⟨r,ur,hr⟩ := select_cells s (fun x => ¬ Reach s p x)
  have both : ∀ x, x ∈ s ↔ x ∈ t ∨ x ∈ r := by
    intro x
    rw [ht, hr]
    by_cases h : Reach s p x <;> simp [h]
  have dis : ∀ x, x ∈ t → x ∉ r :=
    fun x xt xr => ((hr x).mp xr).2 ((ht x).mp xt).2
  refine ⟨t,r,ut,ur,component_connected hp ht,both,?_,?_⟩
  · intro x xt y yr e
    obtain ⟨xs,xp⟩ := (ht x).mp xt
    obtain ⟨ys,yn⟩ := (hr y).mp yr
    exact yn (Reach.close s p x xs xp y ys e)
  · have cover : ∀ x, x ∈ s ↔ x ∈ t ++ r :=
      fun x => (both x).trans (append_mem x t r).symm
    have l := subset_length (t ++ r) s (unique_append _ _ ut ur dis) (fun x => (cover x).mpr)
    have u := subset_length s (t ++ r) us (fun x => (cover x).mp)
    rw [List.length_append] at l u
    exact Nat.le_antisymm l u

abbrev Pipe := Cell → Option Nat

def OpenCells (tube : Pipe) (s : List Cell) := ∀ x, x ∈ s → tube x = none

-- 每个分量只记录它实际接触的管。对于下界，记录所有接触管是必要的。
def Touches (tube : Pipe) (s : List Cell) (i : Nat) :=
  ∃ x, x ∈ s ∧ ∃ y, Adj x y ∧ tube y = some i

structure Zone where
  sites : List Cell
  arms : Junction.Tubes

def Zone.gap (z : Zone) : Junction.Gap := ⟨z.arms, z.sites.length⟩

structure Division (tube : Pipe) (s : List Cell) (zs : List Zone) : Prop where
  count : Junction.charge (zs.map Zone.gap) = s.length
  cover : ∀ p, p ∈ s ↔ ∃ z, z ∈ zs ∧ p ∈ z.sites
  closed : ∀ z, z ∈ zs → ∀ p, p ∈ z.sites → ∀ q, q ∈ s → Adj p q → q ∈ z.sites
  arms : ∀ z, z ∈ zs → ∀ i, i ∈ z.arms ↔ Touches tube z.sites i

-- 全局坐标减去交口中心。平移保持位置列表长度和连通性。
def localize (o p : Cell) : Cell := (p.1 - o.1, p.2 - o.2)

theorem local_adj {o p q : Cell} (e : Adj p q) : Adj (localize o p) (localize o q) := by
  unfold Adj localize at *
  simp only at *
  omega

theorem local_connected {s : List Cell} (conn : Junction.Connected s) (o : Cell) :
    Junction.Connected (s.map (localize o)) := by
  obtain ⟨p,hp⟩ := conn.1
  have mv : ∀ x, x ∈ s → localize o x ∈ s.map (localize o) :=
    fun x hx => List.mem_map.mpr ⟨x,hx,rfl⟩
  refine ⟨⟨_, mv p hp⟩, ?_⟩
  rintro F ⟨x,hx,fx⟩ cl y hy
  obtain ⟨a,ha,ea⟩ := List.mem_map.mp hx
  obtain ⟨b,hb,eb⟩ := List.mem_map.mp hy
  subst x y
  exact conn.2 (fun p => F (localize o p)) ⟨a,ha,fx⟩
    (fun p hp fp q hq e => cl _ (mv p hp) fp _ (mv q hq) (local_adj e)) b hb

-- 仅给静态几何假设。小连通外格集若触及多管，可把每管选出的一个接触格放在一个交口的各臂上。
-- tag 可额外登记每个分量的实际交口来源。默认不要求保留来源。
def Geometry (tube : Pipe) (g : Junction.Net) (D limit : Nat)
    (tag : Zone → Prop := fun _ => True) :=
  ∀ s, Unique s → Junction.Connected s → OpenCells tube s → s.length ≤ limit →
    ∃ ids : Junction.Tubes, tag ⟨s,ids⟩ ∧ Junction.distinct ids ∧ (∀ i, i ∈ ids ↔ Touches tube s i) ∧
      (2 ≤ ids.length → ∃ o a w, Junction.Arms.r a = ids.length ∧
        a.touch (s.map (localize o)) ∧ a.placed D 0 ∧ a.fee = (w : Nat) ∧
        (ids.length = 4 → ∃ v, ids = g.legs v ∧ w = g.weight v))


theorem Geometry.price {tube : Pipe} {g : Junction.Net} {D limit W : Nat} {tag : Zone → Prop}
    (geom : Geometry tube g D limit tag) (scale : 3*(W+1)+6 ≤ 4*D)
    {s : List Cell} (us : Unique s) (conn : Junction.Connected s)
    (ext : OpenCells tube s) (le : s.length ≤ limit) :
    ∃ ids, tag ⟨s,ids⟩ ∧ (∀ i, i ∈ ids ↔ Touches tube s i) ∧
      Junction.rated g (16*D-9) W ⟨ids,s.length⟩ := by
  obtain ⟨ids,stamp,_,seen,loc⟩ := geom s us conn ext le
  refine ⟨ids,stamp,seen,Junction.local_rate scale conn.positive ?_⟩
  intro two
  obtain ⟨o,a,w,ar,touch,place,fee,full⟩ := loc two
  have dpos : 0 < D := by omega
  have bounds := Junction.local_bounds dpos (local_connected conn o) touch place fee
    (by rw [ar]; exact two)
  rw [List.length_map, ar] at bounds
  rcases bounds with ⟨eq,lo⟩ | ⟨eq,lo⟩ | ⟨eq,lo⟩
  · exact .inl ⟨eq, Nat.le_trans (Nat.le_add_right _ w) lo⟩
  · exact .inr (.inl ⟨eq, Nat.le_trans (Nat.le_add_right _ w) lo⟩)
  · obtain ⟨v,hv,toll⟩ := full eq
    exact .inr (.inr ⟨v,hv,eq,toll ▸ lo⟩)

theorem Geometry.divide {tube : Pipe} {g : Junction.Net} {D limit W : Nat} {tag : Zone → Prop}
    (geom : Geometry tube g D limit tag) (scale : 3*(W+1)+6 ≤ 4*D)
    {s : List Cell} (us : Unique s) (ext : OpenCells tube s) (le : s.length ≤ limit)
    (k : Nat) (fuel : s.length ≤ k) :
    ∃ zs, Division tube s zs ∧
      ∀ z, z ∈ zs → tag z ∧ Junction.rated g (16*D-9) W z.gap := by
  induction k generalizing s with
  | zero =>
    cases s with
    | nil => exact ⟨[], ⟨rfl, by simp, by simp, by simp⟩, by simp⟩
    | cons p s => simp at fuel
  | succ k ih =>
    by_cases any : ∃ p, p ∈ s
    · obtain ⟨p,hp⟩ := any
      obtain ⟨t,r,ut,ur,conn,cover,apart,tot⟩ := split_component us hp
      have tp := conn.positive
      have et : OpenCells tube t := fun x hx => ext x ((cover x).mpr (.inl hx))
      have er : OpenCells tube r := fun x hx => ext x ((cover x).mpr (.inr hx))
      obtain ⟨ids,stamp,seen,bill⟩ := geom.price scale ut conn et (by omega)
      obtain ⟨zs,d,pay⟩ := ih ur er (by omega) (by omega)
      let z : Zone := ⟨t,ids⟩
      refine ⟨z :: zs, ⟨?_,?_,?_,?_⟩, ?_⟩
      · simp only [List.map_cons, Junction.charge, d.count]
        exact tot
      · intro x
        rw [cover, d.cover]
        constructor
        · rintro (xt | ⟨a,ha,xa⟩)
          · exact ⟨z, by simp, xt⟩
          exact ⟨a, by simp [ha], xa⟩
        rintro ⟨a,ha,xa⟩
        rcases List.mem_cons.mp ha with eq | old
        · subst a
          exact .inl xa
        exact .inr ⟨a,old,xa⟩
      · intro a ha x hx y hy e
        rcases List.mem_cons.mp ha with eq | old
        · subst a
          exact ((cover y).mp hy).resolve_right (fun yr => apart x hx y yr e)
        have xr := (d.cover x).mpr ⟨a,old,hx⟩
        have yr := ((cover y).mp hy).resolve_left (fun yt => apart y yt x xr (Junction.Adj.symm e))
        exact d.closed a old x hx y yr e
      · intro a ha
        rcases List.mem_cons.mp ha with eq | old
        · subst a
          exact seen
        exact d.arms _ old
      · intro a ha
        rcases List.mem_cons.mp ha with eq | old
        · subst a
          exact ⟨stamp,bill⟩
        exact pay _ old
    cases s with
    | nil => exact ⟨[], ⟨rfl, by simp, by simp, by simp⟩, by simp⟩
    | cons p s => exact False.elim (any ⟨p,by simp⟩)


def Separated (tube : Pipe) := ∀ p q i j, tube p = some i → tube q = some j → Adj p q → i = j

-- Good 传播根所在一侧。若某个管外分量同时接两侧，已找到了跨割分量。
def Good (tube : Pipe) (zs : List Zone) (cut : Junction.Tubes) (p : Cell) :=
  (∃ i, tube p = some i ∧ i ∉ cut) ∨
    ∃ z, z ∈ zs ∧ p ∈ z.sites ∧ ∃ i, i ∈ z.arms ∧ i ∉ cut

theorem Division.linked {tube : Pipe} {zs : List Zone} {s vis : List Cell}
    {u : Junction.Tubes} (d : Division tube s zs) (sep : Separated tube)
    (spec : ∀ p, p ∈ s ↔ p ∈ vis ∧ tube p = none)
    (conn : Junction.Connected vis)
    (root : ∃ p, p ∈ vis ∧ ∃ i, tube p = some i ∧ i ∉ u)
    (meets : ∀ i, i ∈ u → ∃ p, p ∈ vis ∧ tube p = some i) :
    Junction.linked u (zs.map Zone.gap) := by
  intro cut sub nonempty
  have outside : OpenCells tube s := fun p hp => ((spec p).mp hp).2
  obtain ⟨r,hr,k,hk,rout⟩ := root
  have gr : Good tube zs cut r := .inl ⟨k,hk,fun h => rout (sub _ h)⟩
  apply Classical.byContradiction
  intro nocross
  have cl : ClosedOn vis (Good tube zs cut) := by
    intro p _ gp q hq e
    cases eq : tube q with
    | none =>
      have qs := (spec q).mpr ⟨hq,eq⟩
      rcases gp with ⟨i,pi,no⟩ | ⟨z,mem,hp,source⟩
      · obtain ⟨z,hz,qz⟩ := (d.cover q).mp qs
        have inc := (d.arms z hz i).mpr ⟨q,qz,p,Junction.Adj.symm e,pi⟩
        exact Or.inr ⟨z,hz,qz,i,inc,no⟩
      exact Or.inr ⟨z,mem,d.closed z mem p hp q qs e,source⟩
    | some j =>
      rcases gp with ⟨i,pi,no⟩ | ⟨z,mem,hp,source⟩
      · have eqi := sep p q i j pi eq e
        exact Or.inl ⟨j,eq,eqi ▸ no⟩
      refine Or.inl ⟨j,eq,?_⟩
      intro stop
      have inc := (d.arms z mem j).mpr ⟨p,hp,q,e,eq⟩
      exact nocross ⟨z.gap, List.mem_map.mpr ⟨z,mem,rfl⟩, ⟨j,inc,stop⟩, source⟩
  have all := conn.2 _ ⟨r,hr,gr⟩ cl
  have pick : ∃ i, i ∈ cut := by
    cases cut with
    | nil => contradiction
    | cons i _ => exact ⟨i, by simp⟩
  obtain ⟨i,hi⟩ := pick
  obtain ⟨p,hp,pi⟩ := meets i (sub i hi)
  rcases all p hp with ⟨j,pj,no⟩ | ⟨z,mem,pz,_⟩
  · have ij := Option.some.inj (pi.symm.trans pj)
    exact no (ij ▸ hi)
  · have hn := outside p ((d.cover p).mpr ⟨z,mem,pz⟩)
    rw [pi] at hn
    contradiction

#print axioms Walk.connected
#print axioms split_component
#print axioms Geometry.price
#print axioms Geometry.divide
#print axioms Division.linked

end Physical
