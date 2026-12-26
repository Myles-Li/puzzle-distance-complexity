-- SPDX-License-Identifier: MIT
import RootRates

/-!
角落三支管的费用。根至少付 1800s，另有连接则同样至少付 1800s。
两条侧管同时接根也至少付 3600s。与普通交口粗下界合并，迫使根只接主干和一个侧管。
-/
namespace Physical
open TileCharge
variable {d : RootPlan} {k : Nat} {β : Pos k} {B : Board k}
variable {s vis : List Cell} {a z : Zone} {zs os es ss : Zones}
variable {p q : Cell} {i : Bool} {j : Nat}

theorem RootPlan.tip_lo (d : RootPlan) (i : Bool) : 1900*d.scale ≤ d.tip i :=
  Nat.le_add_right _ _

theorem RootStatic.primary (h : RootStatic d β B) (reg : d.corner p = true)
    (tp : d.tube p = some d.P) : d.trunk p := by
  rcases h.layout _ _ reg tp with ⟨_,main⟩ | ⟨i,eq,_⟩
  · exact main
  exact False.elim ((h.different i).1 eq)

theorem RootStatic.lateral (h : RootStatic d β B) (reg : d.corner p = true)
    (tp : d.tube p = some (d.Q i)) : d.branch i p := by
  rcases h.layout _ _ reg tp with ⟨eq,_⟩ | ⟨l,eq,lat⟩
  · exact False.elim ((h.different i).1 eq.symm)
  by_cases same : i = l
  · rwa [same]
  have flip : l = !i := by cases i <;> cases l <;> simp_all
  exact False.elim ((h.different i).2.1 (eq.trans (congrArg d.Q flip)))

theorem RootStatic.offset (h : RootStatic d β B) (reg : d.corner p = true)
    (tp : d.tube p = some j) :
    (j = d.P ∧ -30 ≤ p.1-p.2 ∧ p.1-p.2 ≤ 30) ∨
    (j = d.Q false ∧ (1900*d.scale : Nat) ≤ p.1-p.2 + 7) ∨
    (j = d.Q true ∧ (1900*d.scale : Nat) ≤ p.2-p.1 + 7) := by
  rcases h.layout _ _ reg tp with ⟨eq,x⟩ | ⟨l,eq,x⟩
  · unfold RootPlan.trunk at x
    exact .inl ⟨eq,by omega,by omega⟩
  have bound := d.tip_lo l
  cases l with
  | false =>
    simp [RootPlan.branch,along,across] at x
    exact .inr (.inl ⟨eq,by omega⟩)
  | true =>
    simp [RootPlan.branch,along,across] at x
    exact .inr (.inr ⟨eq,by omega⟩)

theorem RootStatic.spacing (h : RootStatic d β B)
    {a b : Nat} (hp : d.corner p = true) (hq : d.corner q = true)
    (tp : d.tube p = some a) (tq : d.tube q = some b) (diff : a ≠ b) :
    1800*d.scale + 1 ≤ MD p q := by
  have sc := d.large
  have ax := h.offset hp tp
  have bx := h.offset hq tq
  have touch : p.1-p.2-(q.1-q.2) ≤ (MD p q : Int) ∧ q.1-q.2-(p.1-p.2) ≤ (MD p q : Int) := by
    unfold MD
    omega
  rcases ax with ⟨_,_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;>
    rcases bx with ⟨_,_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;> omega

theorem RootStatic.from_origin (h : RootStatic d β B)
    (reg : d.corner p = true) (tp : d.tube p = some j) :
    1800*d.scale + 1 ≤ MD p corner0 := by
  have sc := d.large
  simp only [MD,corner0]
  rcases h.layout _ _ reg tp with ⟨_,x⟩ | ⟨l,_,x⟩
  · unfold RootPlan.trunk RootPlan.depth at x
    omega
  have bound := d.tip_lo l
  cases l <;> simp [RootPlan.branch,along,across] at x <;> omega

theorem RootStatic.not_rest (h : RootStatic d β B)
    (reg : InRegion d true s) (touch : Touches d.tube s j) : j ∉ d.rest := by
  obtain ⟨x,hx,y,e,tp⟩ := touch
  rcases h.layout _ _ (reg x hx y j e tp) tp with ⟨eq,_⟩ | ⟨l,eq,_⟩
  · rw [eq]
    exact (h.different false).2.2.1
  rw [eq]
  exact (h.different l).2.2.2

theorem RootStatic.extra_cost (h : RootStatic d β B)
    (conn : Junction.Connected z.sites) (bad : Extra d z) :
    1800*d.scale ≤ z.sites.length := by
  obtain ⟨⟨i,j,⟨x,hx,p,xp,tp⟩,⟨y,hy,q,yq,tq⟩,diff⟩,reg⟩ := bad
  have lower := h.spacing (reg _ hx _ _ xp tp) (reg _ hy _ _ yq tq) tp tq diff
  have upper := contacts_close conn (Nat.le_refl _) hx hy xp yq
  omega

theorem money_contains (hz : z ∈ zs) : z.sites.length ≤ money zs := by
  obtain ⟨r,_,cost,_⟩ := Junction.take_one (c := z.gap)
    (List.mem_map.mpr ⟨z,hz,rfl⟩ : z.gap ∈ zs.map Zone.gap)
  unfold money
  rw [cost]
  exact Nat.le_add_right _ _

theorem Groups.root_conn (g : Groups d s a zs os es ss) : Junction.Connected a.sites :=
  g.conn _ (by simp)

theorem Groups.touch (g : Groups d s a zs os es ss) (hj : j ∈ a.arms) :
    Touches d.tube a.sites j := (g.div.arms _ (by simp : a ∈ a::zs) _).mp hj

theorem Groups.lower (g : Groups d s a zs os es ss)
    (h : RootStatic d β B) (f : Footprint d vis s) :
    1800*d.scale + 1 ≤ a.sites.length := by
  obtain ⟨j,hj⟩ := g.reached f
  obtain ⟨x,hx,p,e,tp⟩ := g.touch hj
  have fee := h.from_origin (g.centre _ hx _ _ e tp) tp
  have near := adjacent_lip (z := corner0) e
  obtain ⟨b,cover,span⟩ := g.root_conn.bbox
  have ax := cover _ hx
  have ay := cover _ g.first
  unfold Junction.Box.inside at ax ay
  unfold Junction.Box.span at span
  unfold MD at fee near
  omega

theorem Groups.both (g : Groups d s a zs os es ss)
    (h : RootStatic d β B) (left : d.Q false ∈ a.arms) (right : d.Q true ∈ a.arms) :
    3600*d.scale + 1 ≤ a.sites.length := by
  obtain ⟨x,hx,p,xp,tp⟩ := g.touch left
  obtain ⟨y,hy,q,yq,tq⟩ := g.touch right
  have xx := h.lateral (g.centre _ hx _ _ xp tp) tp
  have yy := h.lateral (g.centre _ hy _ _ yq tq) tq
  have lx := d.tip_lo false
  have ly := d.tip_lo true
  have bx : (1900*d.scale : Nat) ≤ x.1 + 3 := by
    simp [RootPlan.branch,along,across] at xx
    unfold Adj at xp
    omega
  have byy : (1900*d.scale : Nat) ≤ y.2 + 3 := by
    simp [RootPlan.branch,along,across] at yy
    unfold Adj at yq
    omega
  obtain ⟨b,cover,span⟩ := g.root_conn.bbox
  have ax := cover _ hx
  have ay := cover _ hy
  have az := cover _ g.first
  unfold Junction.Box.inside at ax ay az
  simp only [corner0] at az
  unfold Junction.Box.span at span
  have := d.large
  omega


theorem Groups.reserve (g : Groups d s a zs os es ss)
    (h : RootStatic d β B) (f : Footprint d vis s) (budget : s.length ≤ d.allowance+1) :
    a.sites.length + money es ≤ 3541*d.scale := by
  have tail := h.tail_info
  have link := g.linked h f tail.2.1
    (fun j hj => h.not_rest g.centre (g.touch hj))
    (fun z hz j hj => h.not_rest (g.extra z hz).2
      ((g.div.arms z (List.mem_cons.mpr (.inr ((g.lists z).mpr (.inr (.inl hz))))) j).mp hj))
  have lo := g.low tail.1 link (Nat.le_of_eq tail.2.2.symm)
  have sum := g.cost
  unfold RootPlan.allowance at budget
  unfold RootPlan.unit RootPlan.D at lo
  have := d.large
  omega

theorem Groups.exhaust (g : Groups d s a zs os es ss)
    (h : RootStatic d β B) (f : Footprint d vis s) (budget : s.length ≤ d.allowance+1) :
    es = [] ∧ ¬ (d.Q false ∈ a.arms ∧ d.Q true ∈ a.arms) := by
  have reserve := g.reserve h f budget
  constructor
  · have low := g.lower h f
    by_cases any : ∃ z, z ∈ es
    · obtain ⟨z,hz⟩ := any
      have mem : z ∈ a::zs := List.mem_cons.mpr (.inr ((g.lists _).mpr (.inr (.inl hz))))
      have c := h.extra_cost (g.conn z mem) (g.extra _ hz)
      have l := money_contains hz
      omega
    cases es with
    | nil => rfl
    | cons z _ => exact False.elim (any ⟨z,by simp⟩)
  · rintro ⟨left,right⟩
    have both := g.both h left right
    omega

theorem Groups.double (g : Groups d s a zs os es ss)
    (h : RootStatic d β B) (f : Footprint d vis s) (budget : s.length ≤ d.allowance+1) :
    ∃ r t, r ∈ a.arms ∧ t ∈ a.arms ∧ r ≠ t := by
  apply Classical.byContradiction
  intro not_two
  obtain ⟨r,hr⟩ := g.reached f
  obtain ⟨_,_,p,_,pr⟩ := g.touch hr
  have rid := h.known p r pr
  obtain ⟨du,mem,num⟩ := Junction.drop_spec (x := r) h.distinct
  rw [if_pos rid,h.total] at num
  have zero := (g.exhaust h f budget).1
  have link := g.linked h f
    (u := Junction.dropId r d.ids) (fun j hj => ((mem j).mp hj).1)
    (fun j hj hj' => not_two ⟨j,r,hj,hr,((mem j).mp hj').2⟩)
    (by simp [zero])
  have extra := g.high du link (by omega)
  have low := g.lower h f
  have sum := g.cost
  unfold RootPlan.allowance at budget
  unfold RootPlan.unit RootPlan.margin RootPlan.D at extra
  have := d.large
  omega

theorem Groups.arm_type (g : Groups d s a zs os es ss)
    (h : RootStatic d β B) (hj : j ∈ a.arms) :
    j = d.P ∨ j = d.Q false ∨ j = d.Q true := by
  obtain ⟨x,hx,p,e,tp⟩ := g.touch hj
  rcases h.layout _ _ (g.centre _ hx _ _ e tp) tp with ⟨eq,_⟩ | ⟨l,eq,_⟩
  · exact .inl eq
  cases l
  · exact .inr (.inl eq)
  exact .inr (.inr eq)

structure Selected (d : RootPlan) (a : Zone) (i : Bool) : Prop where
  primary : d.P ∈ a.arms
  choice : d.Q i ∈ a.arms
  only : ∀ j, j ∈ a.arms → j = d.P ∨ j = d.Q i

theorem Groups.choose (g : Groups d s a zs os es ss)
    (h : RootStatic d β B) (f : Footprint d vis s) (budget : s.length ≤ d.allowance+1) :
    es = [] ∧ ∃ i, Selected d a i := by
  obtain ⟨zero,both⟩ := g.exhaust h f budget
  obtain ⟨r,t,hr,ht,diff⟩ := g.double h f budget
  have any : ∃ i, d.Q i ∈ a.arms := by
    rcases g.arm_type h hr with r0 | r1 | r2
    · rcases g.arm_type h ht with t0 | t1 | t2
      · exact False.elim (diff (r0.trans t0.symm))
      · exact ⟨false,t1 ▸ ht⟩
      exact ⟨true,t2 ▸ ht⟩
    · exact ⟨false,r1 ▸ hr⟩
    exact ⟨true,r2 ▸ hr⟩
  obtain ⟨l,hl⟩ := any
  have just : ∀ j, j ∈ a.arms → j = d.P ∨ j = d.Q l := by
    intro j hj
    rcases g.arm_type h hj with eq | eq | eq
    · exact .inl eq
    · cases l with
      | false => exact .inr eq
      | true => exact False.elim (both ⟨eq ▸ hj,hl⟩)
    cases l with
    | true => exact .inr eq
    | false => exact False.elim (both ⟨hl,eq ▸ hj⟩)
  refine ⟨zero,l,?_,hl,just⟩
  rcases just r hr with r0 | r1
  · exact r0 ▸ hr
  rcases just t ht with t0 | t1
  · exact t0 ▸ ht
  exact False.elim (diff (r1.trans t1.symm))

#print axioms Groups.lower
#print axioms Groups.exhaust
#print axioms Groups.choose

end Physical
