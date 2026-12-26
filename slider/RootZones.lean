-- SPDX-License-Identifier: MIT
import RootInterface

/-!
给实际外部访问集合按连通分量记账。根分量单列。其余多管分量属于角落或普通交口。
分量的编号表完全由接触关系决定，区域分类由静态点对条件推出。
-/
namespace Physical
open TileCharge

variable {k : Nat} {β : Pos k} {B : Board k} {d : RootPlan}
variable {s : List Cell} {zs : List Zone}

abbrev Zones := List Zone
def money (zs : Zones) := Junction.charge (zs.map Zone.gap)
def InRegion (d : RootPlan) (flag : Bool) (s : List Cell) :=
  Around d.tube (fun x => d.corner x = flag) s
def Multiple (tube : Pipe) (s : List Cell) :=
  ∃ i j, Touches tube s i ∧ Touches tube s j ∧ i ≠ j

def PriceList (d : RootPlan) (c : Junction.Gap) :=
  (c.arms.length = 2 ∧ 8*d.D-7 ≤ c.size) ∨
  (c.arms.length = 3 ∧ 12*d.D-8 ≤ c.size) ∨
  (∃ v, c.arms = d.g.legs v ∧ c.arms.length = 4 ∧ d.rate + d.g.weight v ≤ c.size)

structure Ordinary (d : RootPlan) (z : Zone) : Prop where
  far : InRegion d false z.sites
  price : PriceList d z.gap
  guard : Guard d.sw d.body d.g z
  pair : ∀ v, z.arms = d.g.legs v → z.arms.length = 4 →
    ∀ i, d.Q i ∈ z.arms → d.P ∈ z.arms

def Extra (d : RootPlan) (z : Zone) :=
  Multiple d.tube z.sites ∧ InRegion d true z.sites

def Small (z : Zone) := z.arms.length ≤ 1

theorem RootPlan.large (d : RootPlan) : 1 ≤ d.scale := Nat.succ_pos _
theorem RootPlan.positive (d : RootPlan) : 0 < d.D := by
  have := d.large
  unfold RootPlan.D
  omega

theorem RootStatic.region (h : RootStatic d β B)
    (conn : Junction.Connected s) (le : s.length ≤ d.allowance + 1)
    (many : Multiple d.tube s) : ∃ flag, InRegion d flag s := by
  obtain ⟨i,j,⟨x,hx,p,xp,tp⟩,⟨y,hy,q,yq,tq⟩,diff⟩ := many
  refine ⟨d.corner p, ?_⟩
  intro z hz r a zr tr
  by_cases eq : a = i
  · have dj : a ≠ j := fun t => diff (eq.symm.trans t)
    have v := h.split r q a j tr tq dj (contacts_close conn le hz hy zr yq)
    exact v.trans (h.split p q i j tp tq diff (contacts_close conn le hx hy xp yq)).symm
  exact h.split r p a i tr tp eq (contacts_close conn le hz hx zr xp)

theorem RootStatic.near_origin (h : RootStatic d β B)
    (conn : Junction.Connected s) (le : s.length ≤ d.allowance + 1) (start : corner0 ∈ s) :
    InRegion d true s := by
  intro x hx p j xp tp
  obtain ⟨b,cover,span⟩ := conn.bbox
  have ax := cover x hx
  have ay := cover _ start
  have first := adjacent_lip (z := corner0) xp
  apply h.corner p j tp
  unfold Junction.Box.inside at ax ay
  unfold Junction.Box.span at span
  unfold MD at first ⊢
  omega

theorem RootStatic.chart (h : RootStatic d β B)
    (us : Unique s) (conn : Junction.Connected s) (outside : OpenCells d.tube s)
    (le : s.length ≤ d.allowance + 1)
    (many : Multiple d.tube s) (away : InRegion d false s) :
    ∃ ids : Junction.Tubes, (∀ i, i ∈ ids ↔ Touches d.tube s i) ∧ Ordinary d ⟨s,ids⟩ := by
  obtain ⟨pic,dir,pair⟩ := h.charts
  have out : OpenCells d.remote s := by
    intro x hx
    simp [RootPlan.remote, outside x hx]
  obtain ⟨ids,record,_,seen,loc⟩ := pic.geometry s us conn out le
  have rs : ∀ x, x ∈ s → ∀ y i, Adj x y → d.tube y = some i → d.remote y = some i := by
    intro x hx y i e hy
    simp [RootPlan.remote, away x hx y i e hy, hy]
  have spec : ∀ i, i ∈ ids ↔ Touches d.tube s i := by
    intro i
    rw [seen]
    constructor
    · rintro ⟨x,hx,y,e,ty⟩
      unfold RootPlan.remote at ty
      split at ty
      · contradiction
      exact ⟨x,hx,y,e,ty⟩
    rintro ⟨x,hx,y,e,ty⟩
    exact ⟨x,hx,y,e,rs x hx y i e ty⟩
  refine ⟨ids,spec,away,?_,?_,?_⟩
  · obtain ⟨i,j,hi,hj,diff⟩ := many
    have two : 2 ≤ ids.length := by
      by_cases small : ids.length ≤ 1
      · exact False.elim (diff (arm_eq small ((spec _).mpr hi) ((spec _).mpr hj)))
      omega
    obtain ⟨o,a,w,ar,touch,place,fee,full⟩ := loc two
    have bounds := Junction.local_bounds d.positive (local_connected conn o) touch place fee
      (by rw [ar]; exact two)
    rw [List.length_map, ar] at bounds
    unfold PriceList
    rcases bounds with ⟨eq,lo⟩ | ⟨eq,lo⟩ | ⟨eq,lo⟩
    · exact .inl ⟨eq, Nat.le_trans (Nat.le_add_right _ w) lo⟩
    · exact .inr (.inl ⟨eq, Nat.le_trans (Nat.le_add_right _ w) lo⟩)
    · obtain ⟨v,hv,toll⟩ := full eq
      exact .inr (.inr ⟨v,hv,eq,toll ▸ lo⟩)
  · intro m hm active v legs four x hx y hy e
    obtain ⟨real,reg⟩ := record v legs four
    have slot := (h.switches.door m hm active).inside y hy
    exact dir m hm active v real y (reg x hx y _ e (rs x hx y _ e slot)) hy
  · intro v legs four i
    rw [legs]
    exact pair v (record v legs four).1 i

theorem select_numbers (s : Junction.Tubes) (P : Nat → Prop) :
    ∃ t : Junction.Tubes, ∀ x, x ∈ t ↔ x ∈ s ∧ P x := by
  induction s with
  | nil => exact ⟨[],by simp⟩
  | cons i is ih =>
    obtain ⟨t,ht⟩ := ih
    by_cases hi : P i
    · refine ⟨i::t,?_⟩
      intro x
      by_cases eq : x = i
      · subst x
        simp [hi]
      simp [eq,ht]
    refine ⟨t,?_⟩
    intro x
    by_cases eq : x = i
    · subst x
      simp [ht,hi]
    simp [ht,eq]

theorem RootStatic.register (h : RootStatic d β B) (s : List Cell) :
    ∃ ids : Junction.Tubes, ∀ i, i ∈ ids ↔ Touches d.tube s i := by
  obtain ⟨ids,spec⟩ := select_numbers d.ids (Touches d.tube s)
  refine ⟨ids,?_⟩
  intro i
  rw [spec]
  constructor
  · exact And.right
  intro t
  refine ⟨?_,t⟩
  obtain ⟨_,_,y,_,hy⟩ := t
  exact h.known y i hy

theorem RootStatic.classify (h : RootStatic d β B)
    (us : Unique s) (conn : Junction.Connected s) (outside : OpenCells d.tube s)
    (le : s.length ≤ d.allowance + 1) :
    ∃ ids : Junction.Tubes, (∀ i, i ∈ ids ↔ Touches d.tube s i) ∧
      (Ordinary d ⟨s,ids⟩ ∨ Extra d ⟨s,ids⟩ ∨ Small ⟨s,ids⟩) := by
  by_cases many : Multiple d.tube s
  · obtain ⟨flag,reg⟩ := h.region conn le many
    cases flag with
    | false =>
      obtain ⟨ids,spec,ord⟩ := h.chart us conn outside le many reg
      exact ⟨ids,spec,.inl ord⟩
    | true =>
      obtain ⟨ids,spec⟩ := h.register s
      exact ⟨ids,spec,.inr (.inl ⟨many,reg⟩)⟩
  by_cases any : ∃ i, Touches d.tube s i
  · obtain ⟨i,hi⟩ := any
    refine ⟨[i],?_,.inr (.inr (by simp [Small]))⟩
    intro j
    constructor
    · intro eq
      simp at eq
      rwa [eq]
    intro hj
    have eq : j = i := Classical.byContradiction (fun ne => many ⟨j,i,hj,hi,ne⟩)
    simp [eq]
  exact ⟨[],fun i => ⟨fun h => by contradiction, fun h => False.elim (any ⟨i,h⟩)⟩,
    .inr (.inr (by simp [Small]))⟩

theorem split_at_cell {s : List Cell} {p : Cell} (us : Unique s) (hp : p ∈ s) :
    ∃ t r, p ∈ t ∧ p ∉ r ∧ Unique t ∧ Unique r ∧ Junction.Connected t ∧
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
  have pt := (ht p).mpr ⟨hp,Reach.self s p⟩
  refine ⟨t,r,pt,dis p pt,ut,ur,component_connected hp ht,both,?_,?_⟩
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


theorem Division.attach {tube : Pipe} {z : Zone} {r : List Cell}
    (div : Division tube r zs)
    (parts : ∀ x, x ∈ s ↔ x ∈ z.sites ∨ x ∈ r)
    (apart : ∀ x, x ∈ z.sites → ∀ y, y ∈ r → ¬ Adj x y)
    (tot : z.sites.length + r.length = s.length)
    (seen : ∀ i, i ∈ z.arms ↔ Touches tube z.sites i) :
    Division tube s (z::zs) := by
  refine ⟨?_,?_,?_,?_⟩
  · simp only [List.map_cons, Junction.charge, div.count]
    exact tot
  · intro x
    rw [parts, div.cover]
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
      exact ((parts y).mp hy).resolve_right (fun yr => apart x hx y yr e)
    have xr := (div.cover x).mpr ⟨a,old,hx⟩
    have yr := ((parts y).mp hy).resolve_left (fun yt => apart y yt x xr (Junction.Adj.symm e))
    exact div.closed a old x hx y yr e
  · intro a ha
    rcases List.mem_cons.mp ha with eq | old
    · subst a
      exact seen
    exact div.arms _ old

theorem RootStatic.partition (h : RootStatic d β B)
    (us : Unique s) (ext : OpenCells d.tube s) (le : s.length ≤ d.allowance + 1)
    (n : Nat) (fuel : s.length ≤ n) :
    ∃ zs, Division d.tube s zs ∧ ∀ z, z ∈ zs →
      Junction.Connected z.sites ∧ (Ordinary d z ∨ Extra d z ∨ Small z) := by
  induction n generalizing s with
  | zero =>
    cases s with
    | nil => exact ⟨[],⟨rfl,by simp,by simp,by simp⟩,by simp⟩
    | cons => simp at fuel
  | succ n ih =>
    by_cases any : ∃ p, p ∈ s
    · obtain ⟨p,hp⟩ := any
      obtain ⟨t,r,ut,ur,conn,cover,apart,tot⟩ := split_component us hp
      have tp := conn.positive
      have et : OpenCells d.tube t := fun x hx => ext x ((cover x).mpr (.inl hx))
      have er : OpenCells d.tube r := fun x hx => ext x ((cover x).mpr (.inr hx))
      obtain ⟨ids,seen,how⟩ := h.classify ut conn et (by omega)
      obtain ⟨zs,div,classes⟩ := ih ur er (by omega) (by omega)
      let z : Zone := ⟨t,ids⟩
      refine ⟨z::zs,div.attach (z := z) cover apart tot seen,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with eq | old
      · subst a
        exact ⟨conn,how⟩
      exact classes a old
    cases s with
    | nil => exact ⟨[],⟨rfl,by simp,by simp,by simp⟩,by simp⟩
    | cons p s => exact False.elim (any ⟨p,by simp⟩)

-- 将一个表分成两表，保留各表所属关系和原始总价。
theorem split_zones {P Q : Zone → Prop} (zs : Zones)
    (kind : ∀ z, z ∈ zs → P z ∨ Q z) :
    ∃ a b : Zones, (∀ z, z ∈ zs ↔ z ∈ a ∨ z ∈ b) ∧ money zs = money a + money b ∧
      (∀ z, z ∈ a → P z) ∧ (∀ z, z ∈ b → Q z) := by
  induction zs with
  | nil => exact ⟨[],[],by simp,rfl,by simp,by simp⟩
  | cons z zs ih =>
    obtain ⟨a,b,spec,cost,pa,qb⟩ := ih (fun w hw => kind w (List.mem_cons.mpr (.inr hw)))
    have add (v : Zones) : money (z::v) = z.sites.length + money v := rfl
    rcases kind z (by simp) with pz | qz
    · refine ⟨z::a,b,?_,?_,?_,qb⟩
      · intro w
        simp only [List.mem_cons,spec,or_assoc]
      · rw [add,add,cost,Nat.add_assoc]
      intro w hw
      rcases List.mem_cons.mp hw with rfl | old
      · exact pz
      exact pa w old
    refine ⟨a,z::b,?_,?_,pa,?_⟩
    · intro w
      simp only [List.mem_cons,spec]
      exact or_left_comm
    · rw [add,add,cost]
      omega
    intro w hw
    rcases List.mem_cons.mp hw with rfl | old
    · exact qz
    exact qb w old

structure Groups (d : RootPlan) (s : List Cell) (a : Zone) (zs os es ss : Zones) : Prop where
  div : Division d.tube s (a::zs)
  first : corner0 ∈ a.sites
  away : ∀ z, z ∈ zs → corner0 ∉ z.sites
  centre : InRegion d true a.sites
  conn : ∀ z, z ∈ a::zs → Junction.Connected z.sites
  lists : ∀ z, z ∈ zs ↔ z ∈ os ∨ z ∈ es ∨ z ∈ ss
  cost : a.sites.length + money os + money es + money ss = s.length
  main : ∀ z, z ∈ os → Ordinary d z
  extra : ∀ z, z ∈ es → Extra d z
  small : ∀ z, z ∈ ss → Small z

theorem RootStatic.groups (h : RootStatic d β B)
    (us : Unique s) (ext : OpenCells d.tube s) (le : s.length ≤ d.allowance + 1)
    (start : corner0 ∈ s) :
    ∃ a zs os es ss, Groups d s a zs os es ss := by
  obtain ⟨t,r,pt,np,_,ur,conn,cover,apart,tot⟩ := split_at_cell us start
  have er : OpenCells d.tube r := fun x hx => ext x ((cover x).mpr (.inr hx))
  obtain ⟨ids,seen⟩ := h.register t
  let a : Zone := ⟨t,ids⟩
  obtain ⟨zs,div,classes⟩ := h.partition ur er (by omega) _ (Nat.le_refl _)
  obtain ⟨os,other,mem,charge,reg,mix⟩ :=
    split_zones zs (P := Ordinary d) (Q := fun z => Extra d z ∨ Small z)
      (fun z hz => (classes _ hz).2)
  obtain ⟨es,ss,mixmem,mixcost,near,small⟩ := split_zones other mix
  refine ⟨a,zs,os,es,ss,div.attach (z := a) cover apart tot seen,pt,?_,
    h.near_origin (s := t) conn (by omega) pt,?_,?_,?_,reg,near,small⟩
  · exact fun z hz x => np ((div.cover _).mpr ⟨z,hz,x⟩)
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | old
    · exact conn
    exact (classes _ old).1
  · intro z
    rw [mem,mixmem]
  · have rz : money zs = r.length := div.count
    change t.length + money os + money es + money ss = s.length
    omega

#print axioms RootStatic.chart
#print axioms RootStatic.groups

end Physical
