-- SPDX-License-Identifier: MIT
import BridgeCost

/-!
把对任意外分量的 Geometry 条件化为逐点、逐点对的静态检查。
同一交口的四个方向分别有管号和退格量。与管内实际接触的每个点须落在相应臂。
-/
namespace Physical
open TileCharge

structure Ports where
  origin : Cell
  w : Nat
  e : Nat
  n : Nat
  s : Nat
  dw : Nat
  de : Nat
  dn : Nat
  ds : Nat

def Ports.ids (p : Ports) : Junction.Tubes := [p.w,p.e,p.n,p.s]
def Ports.toll (p : Ports) := p.dw + p.de + p.dn + p.ds

def Ports.located (p : Ports) (D i : Nat) (y : Cell) :=
  i ∈ p.ids ∧
  (i = p.w → Junction.west D 0 ⟨localize p.origin y, p.dw⟩) ∧
  (i = p.e → Junction.east D 0 ⟨localize p.origin y, p.de⟩) ∧
  (i = p.n → Junction.north D 0 ⟨localize p.origin y, p.dn⟩) ∧
  (i = p.s → Junction.south D 0 ⟨localize p.origin y, p.ds⟩)

-- 名单中四臂的顺序只用于防止重边实例中混淆两个端点。臂号的集合必须相符。
structure Picture (tube : Pipe) (g : Junction.Net) (D limit : Nat) where
  ports : Nat → Ports
  near : Nat → Cell → Prop
  real : Nat → Prop
  unique : ∀ v w x, near v x → near w x → v = w
  close : ∀ x y i j, tube x = some i → tube y = some j → i ≠ j → MD x y ≤ limit + 1 →
    ∃ v, real v ∧ near v x ∧ near v y
  no_repeat : ∀ v, real v → Junction.distinct (ports v).ids
  count : ∀ v, real v → (g.legs v).length = 4
  distinct : ∀ v, real v → Junction.distinct (g.legs v)
  list : ∀ v, real v → ∀ i, i ∈ g.legs v ↔ i ∈ (ports v).ids
  identify : ∀ v w, real v → g.legs v = g.legs w → v = w
  fee : ∀ v, real v → (ports v).toll = g.weight v
  spot : ∀ v, real v → ∀ y i, near v y → tube y = some i → (ports v).located D i y

variable {tube : Pipe} {g : Junction.Net} {D limit : Nat}

theorem contacts_close {s : List Cell} (conn : Junction.Connected s) (le : s.length ≤ limit)
    {x y p q : Cell} (hx : x ∈ s) (hy : y ∈ s) (xp : Adj x p) (yq : Adj y q) :
    MD p q ≤ limit + 1 := by
  obtain ⟨b,cover,span⟩ := conn.bbox
  have ax := cover x hx
  have ay := cover y hy
  have short : MD x y + 1 ≤ s.length := by
    unfold Junction.Box.inside at ax ay
    unfold Junction.Box.span at span
    unfold MD
    omega
  have first := adjacent_lip (z := y) xp
  have last := adjacent_lip (z := p) yq
  have eq₁ : MD y p = MD p y := by unfold MD; omega
  have eq₂ : MD q p = MD p q := by unfold MD; omega
  omega

def Around (tube : Pipe) (near : Cell → Prop) (s : List Cell) :=
  ∀ x, x ∈ s → ∀ y i, Adj x y → tube y = some i → near y

theorem Picture.around (pic : Picture tube g D limit) {s : List Cell}
    (conn : Junction.Connected s) (le : s.length ≤ limit)
    {i j : Nat} (pi : Touches tube s i) (qj : Touches tube s j) (diff : i ≠ j) :
    ∃ v, pic.real v ∧ Around tube (pic.near v) s := by
  obtain ⟨x,hx,p,xp,tp⟩ := pi
  obtain ⟨y,hy,q,yq,tq⟩ := qj
  obtain ⟨v,real,np,nq⟩ := pic.close p q i j tp tq diff (contacts_close conn le hx hy xp yq)
  refine ⟨v,real,?_⟩
  intro z hz r k zr tr
  by_cases eq : i = k
  · have dj : j ≠ k := fun h => diff (eq.trans h.symm)
    obtain ⟨w,_,nw,nr⟩ := pic.close q r j k tq tr dj (contacts_close conn le hy hz yq zr)
    rwa [pic.unique v w q nq nw]
  obtain ⟨w,_,nw,nr⟩ := pic.close p r i k tp tr eq (contacts_close conn le hx hz xp zr)
  rwa [pic.unique v w p np nw]


-- 导出不同管没有共边格，无须另查每一条实际路线。
theorem Ports.not_adjacent {p : Ports} {i j : Nat} {x y : Cell} (depth : 0 < D)
    (xx : p.located D i x) (yy : p.located D j y) (diff : i ≠ j) (e : Adj x y) : False := by
  obtain ⟨xi,xw,xe,xn,xs⟩ := xx
  obtain ⟨yi,yw,ye,yn,ys⟩ := yy
  simp [Ports.ids] at xi yi
  simp only [Junction.east,Junction.west,Junction.north,Junction.south,localize,Adj] at *
  rcases xi with i₁ | i₂ | i₃ | i₄ <;> rcases yi with j₁ | j₂ | j₃ | j₄ <;> subst i j
  all_goals
    first | exact diff rfl | skip
  all_goals
    first | have xx := xw rfl | have xx := xe rfl | have xx := xn rfl | have xx := xs rfl
  all_goals
    first | have yy := yw rfl | have yy := ye rfl | have yy := yn rfl | have yy := ys rfl
  all_goals clear xw xe xn xs yw ye yn ys diff
  all_goals omega

theorem Picture.separated (pic : Picture tube g D limit) (depth : 0 < D) :
    Separated tube := by
  intro x y i j ix jy e
  by_cases eq : i = j
  · exact eq
  obtain ⟨v,real,px,py⟩ := pic.close x y i j ix jy eq (by rw [adj_md e]; omega)
  exact False.elim (Ports.not_adjacent depth (pic.spot v real _ _ px ix)
      (pic.spot v real _ _ py jy) eq e)

def portID : Option Junction.Tip → Nat → List Nat
| none, _ => []
| some _, i => [i]

def Ports.take (p : Ports) (a : Junction.Arms) :=
  portID a.w p.w ++ portID a.e p.e ++ portID a.n p.n ++ portID a.s p.s

theorem Ports.take_spec (p : Ports) (a : Junction.Arms) (ok : Junction.distinct p.ids) :
    Junction.distinct (p.take a) ∧ a.r = (p.take a).length ∧
    ((p.take a).length = 4 → p.take a = p.ids) := by
  rcases a with ⟨w,e,n,s⟩
  cases w <;> cases e <;> cases n <;> cases s <;>
    simp [Ports.ids,Ports.take,Junction.distinct,Junction.Arms.r,Junction.Arms.tips,
      Junction.point,portID] at ok ⊢
  all_goals simp_all

def TipOK (o : Cell) (s : List Cell) (fee : Nat) (P : Junction.Tip → Prop)
    (hit : Prop) (t : Option Junction.Tip) :=
  Junction.satisfies t P ∧
  (∀ x, x ∈ Junction.point t → ∃ y, y ∈ s.map (localize o) ∧ Adj y x) ∧
  (∀ j i, j ∈ portID t i ↔ j = i ∧ hit) ∧
  (0 ≤ Junction.cutFee t) ∧ (t ≠ none → Junction.cutFee t = (fee : Int))

theorem representative {o : Cell} {s : List Cell} {i fee : Nat}
    {P : Junction.Tip → Prop}
    (site : ∀ x, x ∈ s → ∀ y, Adj x y → tube y = some i → P ⟨localize o y,fee⟩) :
    ∃ t, TipOK o s fee P (Touches tube s i) t := by
  by_cases yes : Touches tube s i
  · obtain ⟨x,hx,y,xy,ty⟩ := yes
    refine ⟨some ⟨localize o y,fee⟩,site x hx y xy ty,?_,?_,?_,?_⟩
    · intro z hz
      simp [Junction.point] at hz
      subst z
      exact ⟨_,List.mem_map.mpr ⟨x,hx,rfl⟩,local_adj xy⟩
    · have h : Touches tube s i := ⟨x,hx,y,xy,ty⟩
      simp [portID,h]
    · simp only [Junction.cutFee]
      omega
    · exact fun _ => rfl
  exact ⟨none, by simp [TipOK,Junction.satisfies, Junction.point,portID,yes,Junction.cutFee]⟩


theorem full_arms (a : Junction.Arms) (num : a.r = 4) :
    a.w ≠ none ∧ a.e ≠ none ∧ a.n ≠ none ∧ a.s ≠ none := by
  rcases a with ⟨w,e,n,s⟩
  cases w <;> cases e <;> cases n <;> cases s <;>
    simp [Junction.Arms.r,Junction.Arms.tips,Junction.point] at num ⊢

theorem concat_ports (s t : List Nat) (x : Nat) : x ∈ s ++ t ↔ x ∈ s ∨ x ∈ t := by
  induction s with
  | nil => simp
  | cons y s ih => simp [ih,or_assoc]

-- 从四个方向各自的接触见证，构造不重复管表和要加回的端点。
theorem Ports.collect (p : Ports) {s : List Cell}
    (ok : Junction.distinct p.ids)
    (around : ∀ x, x ∈ s → ∀ y i, Adj x y → tube y = some i → p.located D i y) :
    ∃ a : Junction.Arms, Junction.distinct (p.take a) ∧
      (∀ i, i ∈ p.take a ↔ Touches tube s i) ∧ a.r = (p.take a).length ∧
      a.touch (s.map (localize p.origin)) ∧ a.placed D 0 ∧ 0 ≤ a.fee ∧
      (a.r = 4 → p.take a = p.ids ∧ a.fee = (p.toll : Int)) := by
  obtain ⟨w,wp,wt,wi,wn,wf⟩ := representative (tube := tube) (s := s) (i := p.w) (o := p.origin)
    (fee := p.dw) (P := Junction.west D 0) (fun x hx y e h => (around x hx y _ e h).2.1 rfl)
  obtain ⟨e,ep,et,ei,en,ef⟩ := representative (tube := tube) (s := s) (i := p.e) (o := p.origin)
    (fee := p.de) (P := Junction.east D 0) (fun x hx y e h => (around x hx y _ e h).2.2.1 rfl)
  obtain ⟨n,np,nt,ni,nn,nf⟩ := representative (tube := tube) (s := s) (i := p.n) (o := p.origin)
    (fee := p.dn) (P := Junction.north D 0) (fun x hx y e h => (around x hx y _ e h).2.2.2.1 rfl)
  obtain ⟨d,dp,dt,di,dn,df⟩ := representative (tube := tube) (s := s) (i := p.s) (o := p.origin)
    (fee := p.ds) (P := Junction.south D 0) (fun x hx y e h => (around x hx y _ e h).2.2.2.2 rfl)
  let a : Junction.Arms := ⟨w,e,n,d⟩
  obtain ⟨uniq,count,full⟩ := p.take_spec a ok
  refine ⟨a,uniq,?_,count,?_,⟨wp,ep,np,dp⟩,?_,?_⟩
  · intro i
    simp only [a,Ports.take,concat_ports,wi,ei,ni,di]
    constructor
    · rintro (((⟨rfl,h⟩ | ⟨rfl,h⟩) | ⟨rfl,h⟩) | ⟨rfl,h⟩) <;> exact h
    intro h
    obtain ⟨x,hx,y,xy,ty⟩ := h
    have ist := (around x hx y i xy ty).1
    have hit : Touches tube s i := ⟨x,hx,y,xy,ty⟩
    simp [Ports.ids] at ist
    rcases ist with rfl | rfl | rfl | rfl <;> simp [hit]
  · intro z hz
    simp only [a,Junction.Arms.tips,append_mem] at hz
    rcases hz with ((hw | he) | hn) | hd
    · exact wt _ hw
    · exact et _ he
    · exact nt _ hn
    exact dt _ hd
  · simp only [a,Junction.Arms.fee]
    omega
  intro four
  obtain ⟨hw,he,hn,hd⟩ := full_arms a four
  refine ⟨full (count.symm.trans four),?_⟩
  simp only [a,Junction.Arms.fee,Ports.toll,wf hw,ef he,nf hn,df hd]
  omega


-- 四臂齐备时保留实测交口的覆盖范围。对重边图，交口身份由有序名单校正。
def Picture.records (pic : Picture tube g D limit) (z : Zone) :=
  ∀ v, z.arms = g.legs v → z.arms.length = 4 → pic.real v ∧ Around tube (pic.near v) z.sites

theorem Picture.geometry (pic : Picture tube g D limit) :
    Geometry tube g D limit pic.records := by
  intro s _ conn _ le
  by_cases many : ∃ i j, Touches tube s i ∧ Touches tube s j ∧ i ≠ j
  · obtain ⟨i,j,hi,hj,diff⟩ := many
    obtain ⟨v,real,reg⟩ := pic.around conn le hi hj diff
    obtain ⟨a,distinct,match_ids,count,touch,place,fee,all⟩ :=
      (pic.ports v).collect (pic.no_repeat v real) (D := D) (tube := tube) (s := s)
        (fun x hx y l e ty => pic.spot v real y l (reg _ hx _ _ e ty) ty)
    by_cases four : a.r = 4
    · obtain ⟨list,toll⟩ := all four
      refine ⟨g.legs v,?_,pic.distinct v real,?_,?_⟩
      · intro w eq _
        have vw := pic.identify v w real eq
        subst w
        exact ⟨real,reg⟩
      · intro k
        rw [pic.list v real k,← list,match_ids]
      · intro _
        have price : a.fee = (g.weight v : Int) := by rw [toll,pic.fee v real]
        exact ⟨(pic.ports v).origin,a,g.weight v,four.trans (pic.count v real).symm,
          touch,place,price,fun _ => ⟨v,rfl,rfl⟩⟩
    refine ⟨(pic.ports v).take a,?_,distinct,match_ids,?_⟩
    · intro _ _ full
      exact False.elim (four (count.trans full))
    intro _
    exact ⟨(pic.ports v).origin,a,a.fee.toNat,count,touch,place,(Int.toNat_of_nonneg fee).symm,
      fun full => False.elim (four (count.trans full))⟩
  by_cases any : ∃ i, Touches tube s i
  · obtain ⟨i,hi⟩ := any
    refine ⟨[i],by simp [Picture.records],by simp [Junction.distinct],?_,by simp⟩
    intro k
    constructor
    · intro ki
      simp at ki
      rwa [ki]
    intro hk
    have eq : k = i := Classical.byContradiction (fun ne => many ⟨k,i,hk,hi,ne⟩)
    simp [eq]
  refine ⟨[],by simp [Picture.records],trivial,?_,by simp⟩
  exact fun i => ⟨fun h => by contradiction, fun h => False.elim (any ⟨i,h⟩)⟩

theorem Geometry.relax {tag weaker : Zone → Prop} (geo : Geometry tube g D limit tag)
    (imp : ∀ z, tag z → weaker z) : Geometry tube g D limit weaker := by
  intro s us con outside le
  obtain ⟨ids,h,rest⟩ := geo s us con outside le
  exact ⟨ids,imp _ h,rest⟩

theorem Picture.ordinary (pic : Picture tube g D limit) : Geometry tube g D limit :=
  pic.geometry.relax (fun _ _ => trivial)

-- 只在逐点登记的交口邻域内核对开关的远端。无需枚举所有走法或所有外分量。
def Picture.direction (pic : Picture tube g D limit) (b : Switches) (ms : List Mark) :=
  ∀ m, m ∈ ms → b.active m = true → ∀ v, pic.real v → ∀ y, pic.near v y → b.far m y →
    v = b.want m

theorem Picture.guarded {b : Switches} {ms : List Mark} {β : Cell}
    (pic : Picture tube g D limit) (ready : Ready b tube β ms) (side : pic.direction b ms) :
    Geometry tube g D limit (Guard b ms g) := by
  apply pic.geometry.relax
  intro z stamp m hm active v legs four x hx y hy e
  obtain ⟨real,reg⟩ := stamp v legs four
  have slot := (ready.door m hm active).inside y hy
  exact side m hm active v real y (reg x hx y _ e slot) hy

#print axioms contacts_close
#print axioms Picture.around
#print axioms Picture.separated
#print axioms Ports.collect
#print axioms Picture.ordinary
#print axioms Picture.guarded

end Physical
