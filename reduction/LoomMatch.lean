-- SPDX-License-Identifier: MIT
import LoomClock

/-! 四阶段带交换。每一对槽位的第二格以同一个布尔下标表示。
    中间两层合为一个稀疏的匹配，首尾两层经此匹配一一对应。 -/
namespace Loom
namespace Match
variable {a L : Int} {r : Nat} {F : Step} {p : Pick r}

abbrev Spot := Nat × Bool

def mate (p : Pick r) (i : Nat) := 3*r+i-p.f i

theorem mate_lt (p : Pick r) {i : Nat} (hi : i<r) : mate p i < 4*r := by
  unfold mate
  omega

theorem mate_inj (p : Pick r) {i j : Nat} (hi : i<r) (hj : j<r)
    (e : mate p i=mate p j) : i=j := by
  have := p.room i hi
  have := p.room j hj
  unfold mate at e
  exact p.right i j hi hj (by omega)

/- 一个编号表示 C 或 X 的一端。其镜像端分别是 Z 或 Y。 -/
def labelOf (p : Pick r) (i : Nat) (s : Bool) : Spot :=
  (if s then mate p i else p.f i,s)

theorem label_lt (p : Pick r) {i : Nat} (hi : i<r) (s : Bool) :
    (labelOf p i s).1 < 4*r := by
  cases s
  · exact Nat.lt_of_lt_of_le (p.room i hi) (by omega)
  exact mate_lt p hi

theorem label_inj (p : Pick r) {i j : Nat} (hi : i<r) (hj : j<r) {s d : Bool}
    (e : labelOf p i s=labelOf p j d) : i=j ∧ s=d := by
  have e₂ : s=d := congrArg Prod.snd e
  subst d
  refine ⟨?_,rfl⟩
  cases s
  · exact p.left i j hi hj (congrArg Prod.fst e)
  exact mate_inj p hi hj (congrArg Prod.fst e)

def plus (x : XY) (b : Bool) : XY := (x.1,x.2+(if b then 1 else 0))

def socket (a L : Int) (r : Nat) (j : Spot) (side : Bool) : XY :=
  let z := center L r
  let i := (j.1:Int)
  match j.2,side with
  | false,false => (a-1,z-2*i)
  | true, false => (a,z+1-6*r+2*i)
  | false,true  => (a,z+1+34*r+2*i)
  | true, true  => (a-1,z-20*r-2*i)

def atSlot (a L : Int) (r : Nat) (j : Spot) (s b : Bool) := plus (socket a L r j s) b

theorem atSlot_in (a L : Int) {j : Spot} (hj : j.1<4*r) (s b : Bool) :
    Inside a L r (atSlot a L r j s b) := by
  rcases j with ⟨j,u⟩
  change j<4*r at hj
  cases u <;> cases s <;> cases b <;>
    simp [Inside,atSlot,plus,socket,center] <;> omega

set_option maxHeartbeats 1000000 in
theorem atSlot_inj {i j : Spot} (hi : i.1<4*r) (hj : j.1<4*r) {s d b c : Bool}
    (e : atSlot a L r i s b=atSlot a L r j d c) : i=j ∧ s=d ∧ b=c := by
  rcases i with ⟨i,u⟩
  rcases j with ⟨j,v⟩
  change i<4*r at hi
  change j<4*r at hj
  cases u <;> cases v <;> cases s <;> cases d <;>
    simp [atSlot,plus,socket,center] at e ⊢ <;>
    cases b <;> cases c <;> simp at e ⊢ <;> omega


variable {I : Type}

/- 每个事件 i 指定一拍和一对起点。rev i 表示哪端是静止行的一对牌。 -/
structure Block (I : Type) where
  has : I → Prop
  time : I → Nat
  port : I → Bool → XY
  rev : I → Bool

def Block.atPos (w : Block I) (i : I) (s b : Bool) := plus (w.port i s) b

structure Ready (a L : Int) (p : Pick r) (lo hi : Nat) (w : Block I) : Prop where
  span : hi ≤ 31*r
  within : ∀ i, w.has i → lo≤w.time i ∧ w.time i<hi
  legal : ∀ i, w.has i → ∀ s b, Inside a L r (w.atPos i s b)
  disjoint : ∀ i j, w.has i → w.has j → ∀ s d b c, w.atPos i s b=w.atPos j d c → i=j
  lower : ∀ i, w.has i → w.port i (w.rev i) = (a-1,cut L p (w.time i))
  upper : ∀ i, w.has i → w.port i (!w.rev i) = (a,cut L p (w.time i)+1+2*(w.time i:Int))
  cover : ∀ t, lo≤t → t<hi → cut L p t = L+300*(r:Int) ∨ ∃ i, w.has i ∧ w.time i=t

def line (a c : Int) (t : Nat) (s : Bool) : XY :=
  if s then (a,c+1+2*(t:Int)) else (a-1,c)

theorem hit_line (a c : Int) (t : Nat) (s b : Bool) :
    Gate a c t (plus (line a c t s) b) = plus (line a c t (!s)) b := by
  cases s <;> cases b <;> simp [line,Gate,plus,show a≠a-1 by omega,show c+1≠c by omega,
    show c+1+2*(t:Int)+1≠c+1+2*(t:Int) by omega]

theorem far_line {c : Int} {t : Nat} {v : XY}
    (h : ∀ s b, v ≠ plus (line a c t s) b) : Gate a c t v=v := by
  have h₀ := h false false
  have h₁ := h false true
  have h₂ := h true false
  have h₃ := h true true
  simp [line,plus] at h₀ h₁ h₂ h₃
  simp [Gate,h₀,h₁,h₂,h₃]

theorem idle {t : Nat} {v : XY} (pos : 0<r) (e : Inside a L r v) :
    Gate a (L+300*(r:Int)) t v=v := by
  apply far_line
  intro s b
  rcases v with ⟨x,y⟩
  cases s <;> cases b <;> simp [Inside,plus,line] at e ⊢ <;> omega

variable {w : Block I} {lo hi : Nat}

theorem lines (ok : Ready a L p lo hi w) {i : I} (hi : w.has i) (s : Bool) :
    line a (cut L p (w.time i)) (w.time i) s = w.port i (if s then !w.rev i else w.rev i) := by
  cases s
  · exact (ok.lower i hi).symm
  exact (ok.upper i hi).symm

theorem hit (h : Law a L r F) (ok : Ready a L p lo hi w) {i : I} (hi : w.has i)
    (s b : Bool) :
    F (w.time i) (cut L p (w.time i)) (w.atPos i s b)=w.atPos i (!s) b := by
  rw [h.on p _ (Nat.lt_of_lt_of_le (ok.within i hi).2 ok.span) _ (ok.legal i hi s b)]
  have g := hit_line a (cut L p (w.time i)) (w.time i) (s != w.rev i) b
  rw [lines ok hi,lines ok hi] at g
  cases e : w.rev i <;> cases s <;> rw [e] at g <;> exact g


theorem miss (pos : 0<r) (h : Law a L r F) (ok : Ready a L p lo hi w) {t : Nat}
    (lt : lo≤t) (ut : t<hi) {v : XY} (live : Inside a L r v)
    (far : ∀ i, w.has i → w.time i=t → ∀ s b, v≠w.atPos i s b) :
    F t (cut L p t) v=v := by
  rw [h.on p _ (Nat.lt_of_lt_of_le ut ok.span) _ live]
  rcases ok.cover t lt ut with empty|⟨i,hi,e⟩
  · rw [empty]
    exact idle pos live
  subst t
  apply far_line
  intro s b
  rw [lines ok hi]
  exact far i hi rfl _ _

theorem hold (pos : 0<r) (h : Law a L r F) (ok : Ready a L p lo hi w) {m n : Nat}
    (start : lo≤m) (stop : n≤hi) (mn : m≤n) {v x : XY}
    (e : play L F p m v=x) (live : Inside a L r x)
    (far : ∀ i, w.has i → m ≤ w.time i → w.time i < n → ∀ s b, x≠w.atPos i s b) :
    play L F p n v=x := by
  induction n with
  | zero =>
    have ne : m=0 := by omega
    subst m
    exact e
  | succ n ih =>
    by_cases ne : m=n+1
    · subst m
      exact e
    rw [play,ih (by omega) (by omega)
      (fun i u l g => far i u l (by omega))]
    apply miss pos h ok (by omega) (by omega) live
    intro i u g
    exact far i u (by omega) (by omega)

theorem keep (pos : 0<r) (h : Law a L r F) (ok : Ready a L p lo hi w)
    (lh : lo≤hi) {v x : XY} (e : play L F p lo v=x) (live : Inside a L r x)
    (far : ∀ i, w.has i → ∀ s b, x≠w.atPos i s b) :
    play L F p hi v=x :=
  hold pos h ok (Nat.le_refl _) (Nat.le_refl _) lh e live (fun i u _ _ => far i u)

theorem run (pos : 0<r) (h : Law a L r F) (ok : Ready a L p lo hi w)
    {i : I} (u : w.has i) {v : XY} {s b : Bool}
    (e : play L F p lo v=w.atPos i s b) : play L F p hi v=w.atPos i (!s) b := by
  obtain ⟨l,g⟩ := ok.within i u
  have before : play L F p (w.time i) v=w.atPos i s b := by
    apply hold pos h ok (Nat.le_refl _) (Nat.le_of_lt g) l e (ok.legal i u _ _)
    intro j hj _ ht d c eq
    exact (Nat.ne_of_lt ht) (congrArg w.time (ok.disjoint i j u hj s d b c eq).symm)
  have after : play L F p (w.time i+1) v=w.atPos i (!s) b := by
    rw [play,before,hit h ok u]
  apply hold pos h ok (by omega) (Nat.le_refl _) g after (ok.legal i u _ _)
  intro j hj ht _ d c eq
  exact (Nat.ne_of_lt ht) (congrArg w.time (ok.disjoint i j u hj _ d b c eq))


/- 首尾两层使用相同的标签。尾层从 Y 端出发，故静止端标记反向。 -/
def outer (a L : Int) (p : Pick r) (phase : Bool) : Block Nat where
  has i := i<r
  time i := if phase then 30*r+i else i
  port i s := socket a L r (labelOf p i s) phase
  rev _ := phase

def middle (a L : Int) (r : Nat) : Block Spot where
  has j := j.1 < 4*r
  time j := if j.2 then 7*r+2*j.1 else 17*r+2*j.1
  port := socket a L r
  rev j := j.2

theorem outPos (a L : Int) (p : Pick r) (phase : Bool) (i : Nat) (s b : Bool) :
    (outer a L p phase).atPos i s b = atSlot a L r (labelOf p i s) phase b := rfl

theorem midPos (a L : Int) (r : Nat) (i : Spot) (s b : Bool) :
    (middle a L r).atPos i s b = atSlot a L r i s b := rfl

theorem cut₀ (L : Int) (p : Pick r) {i : Nat} (hi : i<r) :
    cut L p i = center L r-2*(p.f i:Int) := by simp [cut,hi]

theorem cut₁ (L : Int) (p : Pick r) {i : Nat} (hi : i<4*r) :
    cut L p (7*r+2*i) = center L r-20*r-2*(i:Int) := by
  have cond : 7*r≤7*r+2*i ∧ 7*r+2*i < 15*r ∧ (7*r+2*i-7*r)%2=0 := by omega
  simp only [cut,if_neg (show ¬7*r+2*i<r by omega),if_pos cond,
    show (7*r+2*i-7*r)/2=i by omega]

theorem cut₂ (L : Int) (p : Pick r) {i : Nat} (hi : i<4*r) :
    cut L p (17*r+2*i) = center L r-2*(i:Int) := by
  have cond : 17*r≤17*r+2*i ∧ 17*r+2*i < 25*r ∧ (17*r+2*i-17*r)%2=0 := by omega
  have other : ¬(7*r≤17*r+2*i ∧ 17*r+2*i < 15*r ∧ (17*r+2*i-7*r)%2=0) := by omega
  simp only [cut,if_neg (show ¬17*r+2*i<r by omega),if_neg other,if_pos cond,
    show (17*r+2*i-17*r)/2=i by omega]

theorem cut₃ (L : Int) (p : Pick r) {i : Nat} (hi : i<r) :
    cut L p (30*r+i) = center L r-20*r-2*(mate p i:Int) := by
  have one : ¬(7*r≤30*r+i ∧ 30*r+i < 15*r ∧ (30*r+i-7*r)%2=0) := by omega
  have two : ¬(17*r≤30*r+i ∧ 30*r+i < 25*r ∧ (30*r+i-17*r)%2=0) := by omega
  simp only [cut,if_neg (show ¬30*r+i<r by omega),if_neg one,if_neg two,
    if_pos (show 30*r≤30*r+i ∧ 30*r+i<31*r by omega),show 30*r+i-30*r=i by omega,mate]

theorem outer_ready (a L : Int) (p : Pick r) (phase : Bool) :
    Ready a L p (if phase then 30*r else 0) (if phase then 31*r else r)
      (outer a L p phase) := by
  constructor
  · cases phase <;> simp <;> omega
  · intro i hi
    change i<r at hi
    cases phase <;> simp [outer] <;> omega
  · intro i hi s b
    exact atSlot_in a L (label_lt p hi s) phase b
  · intro i j hi hj s d b c e
    have q := atSlot_inj (label_lt p hi s) (label_lt p hj d) (s:=phase) (d:=phase)
      (b:=b) (c:=c) (a:=a) (L:=L) e
    exact (label_inj p hi hj q.1).1
  · intro i hi
    cases phase <;> simp [outer,socket,labelOf,cut₀ _ _ hi,cut₃ _ _ hi]
  · intro i hi
    have := p.room i hi
    cases phase <;> simp [outer,socket,labelOf,cut₀ _ _ hi,cut₃ _ _ hi] <;> unfold mate <;> omega
  intro t lt ut
  right
  cases phase
  · exact ⟨t,ut,rfl⟩
  simp [outer] at lt ut ⊢
  exact ⟨t-30*r,by omega,by omega⟩


theorem mid_ready (a L : Int) (p : Pick r) :
    Ready a L p r (30*r) (middle a L r) := by
  constructor
  · omega
  · rintro ⟨i,s⟩ hi
    change i<4*r at hi
    cases s <;> simp [middle] <;> omega
  · intro j hi s b
    exact atSlot_in a L hi s b
  · intro i j hi hj s d b c e
    rw [midPos,midPos] at e
    exact (atSlot_inj hi hj e).1
  · rintro ⟨i,s⟩ hi
    change i<4*r at hi
    cases s <;> simp [middle,socket,cut₁ _ _ hi,cut₂ _ _ hi]
  · rintro ⟨i,s⟩ hi
    change i<4*r at hi
    cases s <;> simp [middle,socket,cut₁ _ _ hi,cut₂ _ _ hi] <;> omega
  intro t lt ut
  by_cases c₁ : 7*r≤t ∧ t<15*r ∧ (t-7*r)%2=0
  · right
    refine ⟨((t-7*r)/2,true),?_,?_⟩ <;> simp [middle] <;> omega
  by_cases c₂ : 17*r≤t ∧ t<25*r ∧ (t-17*r)%2=0
  · right
    refine ⟨((t-17*r)/2,false),?_,?_⟩ <;> simp [middle] <;> omega
  left
  simp only [cut,if_neg (Nat.not_lt.mpr lt),if_neg c₁,if_neg c₂,
    if_neg (show ¬(30*r≤t ∧ t<31*r) by omega)]

theorem first_ready (a L : Int) (p : Pick r) :
    Ready a L p 0 r (outer a L p false) := outer_ready a L p false

theorem last_ready (a L : Int) (p : Pick r) :
    Ready a L p (30*r) (31*r) (outer a L p true) := outer_ready a L p true

theorem first_hit (pos : 0<r) (h : Law a L r F) (p : Pick r) {i : Nat} (hi : i<r) (s b : Bool) :
    play L F p r (atSlot a L r (labelOf p i s) false b) =
      atSlot a L r (labelOf p i (!s)) false b :=
  run pos h (first_ready a L p) (i:=i) hi (s:=s) (b:=b) rfl

theorem mid_hit (pos : 0<r) (h : Law a L r F) {v : XY} {j : Spot} (hj : j.1<4*r)
    {s b : Bool} (e : play L F p r v=atSlot a L r j s b) :
    play L F p (30*r) v=atSlot a L r j (!s) b :=
  run pos h (mid_ready a L p) (i:=j) hj (s:=s) (b:=b) e

theorem last_hit (pos : 0<r) (h : Law a L r F) {v : XY} {i : Nat} (hi : i<r)
    {s b : Bool} (e : play L F p (30*r) v=atSlot a L r (labelOf p i s) true b) :
    play L F p (31*r) v=atSlot a L r (labelOf p i (!s)) true b :=
  run pos h (last_ready a L p) (i:=i) hi (s:=s) (b:=b) e


def Named (p : Pick r) (j : Spot) := ∃ i, i<r ∧ ∃ s, labelOf p i s=j

theorem far_outer {j : Spot} (hj : j.1<4*r) {s phase : Bool} (a L : Int)
    (h : s≠phase ∨ ¬Named p j) (b : Bool) :
    ∀ i, (outer a L p phase).has i → ∀ d c,
      atSlot a L r j s b≠(outer a L p phase).atPos i d c := by
  intro i hi d c e
  rw [outPos] at e
  obtain ⟨eq,es,_⟩ := atSlot_inj hj (label_lt p hi d) e
  rcases h with ne|noname
  · exact ne es
  exact noname ⟨i,hi,d,eq.symm⟩

theorem first_keep (pos : 0<r) (h : Law a L r F) (p : Pick r) {j : Spot} (hj : j.1<4*r)
    {s : Bool} (u : s≠false ∨ ¬Named p j) (b : Bool) :
    play L F p r (atSlot a L r j s b)=atSlot a L r j s b :=
  keep pos h (first_ready a L p) (Nat.zero_le _) rfl (atSlot_in a L hj _ _)
    (far_outer hj a L u b)

theorem last_keep (pos : 0<r) (h : Law a L r F) {v : XY} {j : Spot} (hj : j.1<4*r)
    {s b : Bool} (u : s≠true ∨ ¬Named p j) (e : play L F p (30*r) v=atSlot a L r j s b) :
    play L F p (31*r) v=atSlot a L r j s b :=
  keep pos h (last_ready a L p) (by omega) e (atSlot_in a L hj _ _)
    (far_outer hj a L u b)

theorem finish_slot (pos : 0<r) (h : Law a L r F) (p : Pick r) {j : Spot} (hj : j.1<4*r)
    (s b : Bool) :
    play L F p (31*r) (atSlot a L r j s b)=atSlot a L r j (!s) b := by
  cases s
  · by_cases u : Named p j
    · obtain ⟨i,hi,t,rfl⟩ := u
      have a₀ := first_hit pos h p hi t b
      have a₁ := mid_hit pos h (label_lt p hi _) a₀
      have a₂ := last_hit pos h hi (s:=!t) a₁
      simpa using a₂
    have k := first_keep pos h p hj (s:=false) (Or.inr u) b
    exact last_keep pos h hj (Or.inr u) (mid_hit pos h hj k)
  have k := first_keep pos h p hj (s:=true) (Or.inl (by decide)) b
  exact last_keep pos h hj (Or.inl (by decide)) (mid_hit pos h hj k)

theorem untouched (pos : 0<r) (h : Law a L r F) (p : Pick r) {v : XY}
    (live : Inside a L r v) (far : ∀ j : Spot, j.1<4*r → ∀ s b, v≠atSlot a L r j s b) :
    play L F p (31*r) v=v := by
  have none (phase : Bool) : ∀ i, (outer a L p phase).has i → ∀ d c,
      v≠(outer a L p phase).atPos i d c :=
    fun i hi s b => far _ (label_lt p hi s) phase b
  have start := keep pos h (first_ready a L p) (Nat.zero_le _) (v:=v) rfl live (none false)
  have mid := keep pos h (mid_ready a L p) (by omega) start live far
  exact keep pos h (last_ready a L p) (by omega) mid live (none true)

theorem outside (h : Law a L r F) (p q : Pick r) {v : XY} (out : ¬Inside a L r v)
    (t : Nat) (ht : t≤31*r) :
    ¬Inside a L r (play L F p t v) ∧ play L F p t v=play L F q t v := by
  induction t with
  | zero => exact ⟨out,rfl⟩
  | succ t ih =>
    obtain ⟨no,same⟩ := ih (by omega)
    obtain ⟨live,e⟩ := h.off p q t ht _ no
    rw [play,play]
    exact ⟨live,e.trans (congrArg _ same)⟩

end Match

open Match

/- 所有初态的终态均与所选的逐行编码无关，包含窗口之外的点。 -/
theorem close {a L : Int} {r : Nat} {F : Step} (pos : 0<r) (h : Law a L r F) :
    Final a L r F := by
  intro p q v
  by_cases live : Inside a L r v
  · by_cases slot : ∃ j : Spot, j.1<4*r ∧ ∃ s b, v=atSlot a L r j s b
    · obtain ⟨j,hj,s,b,rfl⟩ := slot
      rw [finish_slot pos h p hj,finish_slot pos h q hj]
    have far : ∀ j : Spot, j.1<4*r → ∀ s b, v≠atSlot a L r j s b :=
      fun j hj s b e => slot ⟨j,hj,s,b,e⟩
    rw [untouched pos h p live far,untouched pos h q live far]
  exact (outside h p q live _ (Nat.le_refl _)).2

/- C_j 的第一个点能读出是否命中，命中时还能读出 k。
   由 j+k=3r+i 唯一恢复 i。 -/
theorem encode {a L : Int} {r : Nat} {F : Step} (pos : 0<r) (h : Law a L r F) :
    Split a L r F := by
  intro p q same i hi
  have lj := label_lt p hi false
  have e := same _ (atSlot_in a L lj false false)
  rw [first_hit pos h p hi] at e
  by_cases u : Named q (labelOf p i false)
  · obtain ⟨m,hm,s,lab⟩ := u
    have hs : s=false := congrArg Prod.snd lab
    subst s
    have c : q.f m=p.f i := congrArg Prod.fst lab
    rw [← lab,first_hit pos h q hm] at e
    have z := (atSlot_inj (label_lt p hi _) (label_lt q hm _) e).1
    have x : mate p i=mate q m := congrArg Prod.fst z
    unfold mate at x
    have := p.room i hi
    have := q.room m hm
    have im : i=m := by omega
    subst m
    exact c.symm
  rw [first_keep pos h q lj (Or.inr u)] at e
  have z := (atSlot_inj (label_lt p hi _) lj e).1
  have bad : true=false := congrArg Prod.snd z
  contradiction

#print axioms close
#print axioms encode

end Loom
