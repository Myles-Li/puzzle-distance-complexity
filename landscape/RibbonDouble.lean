/-
SPDX-License-Identifier: MIT
将正交整数图形放大二倍。偶序格是旧格的二倍，奇序格是相邻旧格之和。
只依赖 RibbonLayout，不引入新模板或额外的分离条件。
-/
import RibbonLayout
namespace RibbonLayout
open DirectedTRVB DirectedTRVB.Cubic TileCharge
set_option maxHeartbeats 1400000

def twice (x : Cell) : Cell := (2*x.1,2*x.2)
def midpoint (x y : Cell) : Cell := (x.1+y.1,x.2+y.2)
def delta (x y : Cell) : Cell := (y.1-x.1,y.2-x.2)

variable {x y u v : Cell} {m : Int}

theorem twice_inj (eq : twice x=twice y) : x=y := by
  simp only [twice,Prod.mk.injEq] at eq
  apply Prod.ext <;> omega

theorem twice_origin : twice origin=origin := rfl

theorem twice_box (h : InBox m x) : InBox (2*m) (twice x) := by
  unfold InBox at h
  simp only [InBox,twice]
  omega

theorem midpoint_box (h : InBox m x) (k : InBox m y) : InBox (2*m) (midpoint x y) := by
  unfold InBox at h k
  simp only [InBox,midpoint]
  omega

theorem mid_step (h : Adj x y) :
    Adj (twice x) (midpoint x y) ∧ Adj (midpoint x y) (twice y) := by
  unfold Adj at h
  simp only [Adj,midpoint,twice]
  omega

theorem mid_odd (h : Adj x y) (z : Cell) : midpoint x y≠twice z := by
  intro e
  unfold Adj at h
  simp only [midpoint,twice,Prod.mk.injEq] at e
  omega

-- 中点重合强制旧的无向单位边重合。
theorem mid_owner (h : Adj x y) (g : Adj u v) (e : midpoint x y=midpoint u v) :
    (x=u ∧ y=v) ∨ (x=v ∧ y=u) := by
  unfold Adj at h g
  simp only [midpoint,Prod.mk.injEq] at e
  have cases : ((x.1=u.1 ∧ x.2=u.2) ∧ (y.1=v.1 ∧ y.2=v.2)) ∨
      ((x.1=v.1 ∧ x.2=v.2) ∧ (y.1=u.1 ∧ y.2=u.2)) := by omega
  rcases cases with (⟨⟨a,b⟩,⟨c,d⟩⟩|⟨⟨a,b⟩,⟨c,d⟩⟩)
  · exact Or.inl ⟨Prod.ext a b,Prod.ext c d⟩
  · exact Or.inr ⟨Prod.ext a b,Prod.ext c d⟩

namespace Path
variable {p q : Path} {i j : Nat}

def double (p : Path) : Path :=
  ⟨2*p.len,fun k => if k%2=0 then twice (p.pos (k/2))
    else midpoint (p.pos (k/2)) (p.pos (k/2+1))⟩

@[simp] theorem double_len (p : Path) : p.double.len=2*p.len := rfl

theorem double_even (p : Path) (i : Nat) : p.double.pos (2*i) = twice (p.pos i) := by
  simp only [double,if_pos (show (2*i)%2=0 by omega),show 2*i/2=i by omega]

theorem double_odd (p : Path) (i : Nat) :
    p.double.pos (2*i+1)=midpoint (p.pos i) (p.pos (i+1)) := by
  simp only [double,if_neg (show ¬(2*i+1)%2=0 by omega),show (2*i+1)/2=i by omega]

theorem index_pair (k : Nat) : (∃ j, k=2*j) ∨ ∃ j, k=2*j+1 := by
  by_cases e : k%2=0
  · exact Or.inl ⟨k/2,by omega⟩
  · exact Or.inr ⟨k/2,by omega⟩

@[simp] theorem double_start (p : Path) : p.double.start=twice p.start := rfl
@[simp] theorem double_finish (p : Path) : p.double.finish=twice p.finish := double_even p p.len
theorem double_first (p : Path) : p.double.first=midpoint p.start p.first := rfl
theorem double_last (hp : p.Simple) :
    p.double.last=midpoint p.last p.finish := by
  have := hp.pos
  rw [last,double_len,show 2*p.len-1=2*(p.len-1)+1 by omega,double_odd,
    show p.len-1+1=p.len by omega]
  rfl

theorem first_direction (p : Path) :
    delta p.double.start p.double.first = delta p.start p.first := by
  rw [double_start,double_first]
  apply Prod.ext <;> simp only [delta,twice,midpoint] <;> omega

theorem last_direction (hp : p.Simple) :
    delta p.double.finish p.double.last = delta p.finish p.last := by
  rw [double_finish,double_last hp]
  apply Prod.ext <;> simp only [delta,twice,midpoint] <;> omega

theorem Simple.double (hp : p.Simple) : p.double.Simple := by
  have len := hp.pos
  constructor
  · rw [double_len]; omega
  · intro k hk
    rw [double_len] at hk
    rcases index_pair k with ⟨i,rfl⟩|⟨i,rfl⟩
    · rw [double_even,double_odd]
      exact (mid_step (hp.step _ (by omega))).1
    · rw [double_odd,show 2*i+1+1=2*(i+1) by omega,double_even]
      exact (mid_step (hp.step _ (by omega))).2
  · intro k l hk hl same
    rw [double_len] at hk hl
    rcases index_pair k with ⟨i,rfl⟩|⟨i,rfl⟩ <;>
      rcases index_pair l with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [double_even,double_even] at same
      have := hp.inj i j (by omega) (by omega) (twice_inj same)
      omega
    · rw [double_even,double_odd] at same
      exact False.elim (mid_odd (hp.step j (by omega)) _ same.symm)
    · rw [double_odd,double_even] at same
      exact False.elim (mid_odd (hp.step i (by omega)) _ same)
    · rw [double_odd,double_odd] at same
      rcases mid_owner (hp.step i (by omega)) (hp.step j (by omega)) same with a|b
      · have := hp.inj i j (by omega) (by omega) a.1
        omega
      · have x := hp.inj i (j+1) (by omega) (by omega) b.1
        have y := hp.inj (i+1) j (by omega) (by omega) b.2
        omega

theorem double_has (h : p.double.Has x) :
    (∃ z, p.Has z ∧ x=twice z) ∨
    (∃ i, i<p.len ∧ x=midpoint (p.pos i) (p.pos (i+1))) := by
  obtain ⟨k,hk,e⟩ := h
  rw [double_len] at hk
  rcases index_pair k with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact Or.inl ⟨_,⟨i,by omega,rfl⟩,e.symm.trans (double_even _ _)⟩
  · exact Or.inr ⟨i,by omega,e.symm.trans (double_odd _ _)⟩

theorem double_inner (h : p.double.Interior x) :
    (∃ z, p.Interior z ∧ x=twice z) ∨
    (∃ i, i<p.len ∧ x=midpoint (p.pos i) (p.pos (i+1))) := by
  obtain ⟨k,pk,hk,e⟩ := h
  rw [double_len] at hk
  rcases index_pair k with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact Or.inl ⟨_,⟨i,by omega,by omega,rfl⟩,e.symm.trans (double_even _ _)⟩
  · exact Or.inr ⟨i,by omega,e.symm.trans (double_odd _ _)⟩

theorem double_box (bound : ∀ z, p.Has z → InBox m z) (h : p.double.Has x) :
    InBox (2*m) x := by
  rcases double_has h with ⟨z,old,rfl⟩|⟨i,hi,rfl⟩
  · exact twice_box (bound z old)
  · exact midpoint_box (bound _ ⟨i,by omega,rfl⟩) (bound _ ⟨i+1,by omega,rfl⟩)


theorem At.members (a : p.At x y) : p.Has x ∧ p.Has y := by
  obtain ⟨i,hi,⟨left,right⟩|⟨left,right⟩⟩ := a
  · exact ⟨⟨i,by omega,left⟩,⟨i+1,by omega,right⟩⟩
  · exact ⟨⟨i+1,by omega,right⟩,⟨i,by omega,left⟩⟩

theorem At.symm' (a : p.At x y) : p.At y x := by
  obtain ⟨i,hi,h⟩ := a
  exact ⟨i,hi,h.symm⟩

theorem Simple.not_end (hp : p.Simple) (h : p.Interior x) : ¬p.End x := by
  obtain ⟨i,pi,hi,rfl⟩ := h
  rintro (e|e)
  · have := hp.inj i 0 (by omega) (by omega) e; omega
  · have := hp.inj i p.len (by omega) (by omega) e; omega

theorem interior_in_step (a : p.At x y) (two : 2≤p.len) :
    p.Interior x ∨ p.Interior y := by
  obtain ⟨i,hi,e⟩ := a
  by_cases pi : 0<i
  · rcases e with ⟨left,_⟩|⟨left,_⟩
    · exact Or.inl ⟨i,pi,hi,left⟩
    · exact Or.inr ⟨i,pi,hi,left⟩
  · rcases e with ⟨_,right⟩|⟨_,right⟩
    · exact Or.inr ⟨i+1,by omega,by omega,right⟩
    · exact Or.inl ⟨i+1,by omega,by omega,right⟩

theorem Simple.first_step (hp : p.Simple) : Adj p.start p.first := hp.step 0 hp.pos

theorem Simple.last_step (hp : p.Simple) : Adj p.finish p.last := by
  have := hp.pos
  have h := hp.step (p.len-1) (by omega)
  rw [show p.len-1+1=p.len by omega] at h
  unfold Adj at h
  unfold Adj finish last
  omega

theorem Simple.at_first (hp : p.Simple) : p.At p.start p.first :=
  ⟨0,hp.pos,Or.inl ⟨rfl,rfl⟩⟩

theorem Simple.at_last (hp : p.Simple) : p.At p.finish p.last := by
  have := hp.pos
  exact ⟨p.len-1,by omega,Or.inr ⟨rfl,by rw [show p.len-1+1=p.len by omega]; rfl⟩⟩

theorem Simple.first_inner (_hp : p.Simple) (two : 2≤p.len) :
    p.Interior p.first := ⟨1,by decide,by omega,rfl⟩

theorem Simple.last_inner (_hp : p.Simple) (two : 2≤p.len) :
    p.Interior p.last := ⟨p.len-1,by omega,by omega,rfl⟩

theorem delta_inj (h : delta x y=delta x u) : y=u := by
  simp only [delta,Prod.mk.injEq] at h
  apply Prod.ext <;> omega

-- 内点的前后邻格不同，因此从内点看去的两个单位方向也不同。
theorem Simple.both (hp : p.Simple) (pi : 0<i) (hi : i<p.len) :
    Adj (p.pos i) (p.pos (i-1)) ∧ Adj (p.pos i) (p.pos (i+1)) ∧
    p.pos (i-1) ≠ p.pos (i+1) ∧
    delta (p.pos i) (p.pos (i-1)) ≠ delta (p.pos i) (p.pos (i+1)) := by
  have prev := hp.step (i-1) (by omega)
  rw [show i-1+1=i by omega] at prev
  have ne : p.pos (i-1)≠p.pos (i+1) := fun eq => by
    have := hp.inj (i-1) (i+1) (by omega) (by omega) eq
    omega
  refine ⟨?_,hp.step i hi,ne,fun eq => ne (delta_inj eq)⟩
  unfold Adj at prev ⊢
  omega

theorem Simple.two (hp : p.Simple) : 2≤p.double.len := by
  have := hp.pos
  rw [double_len]
  omega

theorem Simple.inner_at (hp : p.Simple) (hi : p.Interior x) :
    ∃ y z, Adj x y ∧ Adj x z ∧ y≠z ∧ p.At x y ∧ p.At x z := by
  obtain ⟨i,pi,hi,rfl⟩ := hi
  obtain ⟨a,b,c,_⟩ := hp.both pi hi
  exact ⟨_,_,a,b,c,⟨i-1,by omega,Or.inr ⟨rfl,by rw [show i-1+1=i by omega]⟩⟩,
    ⟨i,hi,Or.inl ⟨rfl,rfl⟩⟩⟩

end Path

namespace Drawing
variable {W : Type} {a : Drawing W} {d : Digraph W} {e f : Link W}

def double (a : Drawing W) : Drawing W :=
  ⟨fun v => twice (a.loc v),fun e => (a.edge e).double⟩

@[simp] theorem double_loc (a : Drawing W) (v : Point W) :
    a.double.loc v=twice (a.loc v) := rfl
@[simp] theorem double_edge (a : Drawing W) (e : Link W) :
    a.double.edge e=(a.edge e).double := rfl

theorem double_begin (a : Drawing W) (e : Link W) :
    a.double.beginAt e=twice (a.beginAt e) := by
  cases e with
  | free => rfl
  | rigid v => cases v <;> rfl

theorem Valid.double_meet (h : a.Valid d m) (e f : Link W) (x : Cell)
    (p : (a.edge e).double.Has x) (q : (a.edge f).double.Has x) (ne : e≠f) :
    (a.edge e).double.End x ∧ (a.edge f).double.End x := by
  rcases Path.double_has p with ⟨u,old,rfl⟩|⟨i,hi,rfl⟩
  · rcases Path.double_has q with ⟨v,also,same⟩|⟨j,hj,same⟩
    · have uv := twice_inj same
      subst v
      obtain ⟨le,ri⟩ := h.meet e f u old also ne
      constructor
      · rcases le with lhs|lhs <;> simp [Path.End,lhs]
      · rcases ri with rhs|rhs <;> simp [Path.End,rhs]
    · exact False.elim (mid_odd ((h.simple f).step _ hj) _ same.symm)
  · rcases Path.double_has q with ⟨v,_,same⟩|⟨j,hj,same⟩
    · exact False.elim (mid_odd ((h.simple e).step _ hi) _ same)
    · have adj := mid_owner ((h.simple e).step _ hi) ((h.simple f).step _ hj) same
      apply False.elim
      apply ne
      apply h.owner e f _ _ ⟨i,hi,Or.inl ⟨rfl,rfl⟩⟩
      refine ⟨j,hj,?_⟩
      rcases adj with ⟨a,b⟩|⟨a,b⟩
      · exact Or.inl ⟨a.symm,b.symm⟩
      · exact Or.inr ⟨b.symm,a.symm⟩

theorem Valid.double_owner (h : a.Valid d m) (e f : Link W) (x y : Cell)
    (p : (a.edge e).double.At x y) (q : (a.edge f).double.At x y) : e=f := by
  by_cases ne : e=f
  · exact ne
  rcases Path.interior_in_step p (h.simple e).two with ix|iy
  · have ends := h.double_meet e f x p.members.1 q.members.1 ne
    exact False.elim ((h.simple e).double.not_end ix ends.1)
  · have ends := h.double_meet e f y p.members.2 q.members.2 ne
    exact False.elim ((h.simple e).double.not_end iy ends.1)

theorem Valid.double (h : a.Valid d m) : a.double.Valid d (2*m) := by
  refine ⟨fun v => twice_box (h.vertices v),?_,?_,fun e => (h.simple e).double,
    fun e _ hx => Path.double_box (h.bounds e) hx,?_,?_,?_,?_,
    h.double_meet,h.double_owner⟩
  · intro v hv
    exact h.off v (twice_inj (hv.trans twice_origin.symm))
  · exact fun _ _ eq => h.unique _ _ (twice_inj eq)
  · intro e
    rw [double_edge,Path.double_start,h.head,double_begin]
  · intro e
    rw [double_edge,Path.double_finish,h.tail,double_loc]
  · rw [double_edge,Path.double_first,h.head,h.root]
    rfl
  · intro e z hz
    rcases Path.double_inner hz with ⟨p,mem,rfl⟩|⟨i,hi,rfl⟩
    · obtain ⟨off,other⟩ := h.inner e _ mem
      exact ⟨fun eq => off (twice_inj (eq.trans twice_origin.symm)),
             fun v eq => other v (twice_inj eq)⟩
    · have odd := mid_odd ((h.simple e).step i hi)
      exact ⟨fun eq => odd origin (eq.trans twice_origin.symm),fun v => odd _⟩


theorem Valid.long (h : a.Valid d m) (e : Link W) : 2≤(a.double.edge e).len :=
  (h.simple e).two

theorem Valid.ports (h : a.Valid d m) (e : Link W) :
    (a.double.edge e).Interior (a.double.edge e).first ∧
    (a.double.edge e).Interior (a.double.edge e).last :=
  ⟨(h.double.simple e).first_inner (h.long e),(h.double.simple e).last_inner (h.long e)⟩

theorem Valid.head_step (h : a.Valid d m) (e : Link W) :
    Adj (a.beginAt e) (a.edge e).first := by
  rw [←h.head]
  exact (h.simple e).first_step

theorem Valid.tail_step (h : a.Valid d m) (e : Link W) :
    Adj (a.loc (Cubic.dst d e)) (a.edge e).last := by
  rw [←h.tail]
  exact (h.simple e).last_step

theorem Valid.head_at (h : a.Valid d m) (e : Link W) :
    (a.edge e).At (a.beginAt e) (a.edge e).first := by
  rw [←h.head]
  exact (h.simple e).at_first

theorem Valid.tail_at (h : a.Valid d m) (e : Link W) :
    (a.edge e).At (a.loc (Cubic.dst d e)) (a.edge e).last := by
  rw [←h.tail]
  exact (h.simple e).at_last

theorem Valid.head_direction (h : a.Valid d m) (e : Link W) :
    delta (a.double.beginAt e) (a.double.edge e).first =
    delta (a.beginAt e) (a.edge e).first := by
  rw [←h.double.head,←h.head]
  exact Path.first_direction _

theorem Valid.tail_direction (h : a.Valid d m) (e : Link W) :
    delta (a.double.loc (Cubic.dst d e)) (a.double.edge e).last =
    delta (a.loc (Cubic.dst d e)) (a.edge e).last := by
  rw [←h.double.tail,←h.tail]
  exact Path.last_direction (h.simple e)

theorem RootOrder.double (order : a.RootOrder) (h : a.Valid d m) : a.double.RootOrder := by
  constructor
  · rw [double_edge,Path.double_last (h.simple _),order.west,h.tail,double_loc]
    simp only [Cubic.dst,midpoint,twice,Prod.mk.injEq]; omega
  · rw [double_edge,Path.double_first,order.north,h.head,double_loc]
    simp only [beginAt,midpoint,twice,Prod.mk.injEq]; omega
  · rw [double_edge,Path.double_first,order.right,h.head,double_loc]
    simp only [beginAt,midpoint,twice,Prod.mk.injEq]; omega

-- 不同弧在同一格出发的单位方向必不同，适用于起点、终点、内点。
theorem Valid.fan (h : a.Valid d m) (ne : e≠f)
    (pe : (a.edge e).At x y) (pf : (a.edge f).At x u) :
    y ≠ u ∧ delta x y ≠ delta x u := by
  have diff : y≠u := fun eq => ne (h.owner e f x y pe (eq.symm ▸ pf))
  exact ⟨diff,fun eq => diff (Path.delta_inj eq)⟩

theorem Valid.outgoing (h : a.Valid d m) (v : V W) (b : Bool) :
    (a.edge (.free (v,b))).At (a.loc (v,true)) (a.edge (.free (v,b))).first :=
  h.head_at _

theorem Valid.incoming (h : a.Valid d m) (v : V W) (b : Bool) :
    (a.edge (.free (d.entering v b))).At (a.loc (v,false))
      (a.edge (.free (d.entering v b))).last := by
  have := h.tail_at (.free (d.entering v b))
  simpa only [Cubic.dst,d.correct] using this

theorem Valid.two_in (h : a.Valid d m) (v : V W) :
    (a.edge (.free (d.entering v false))).last ≠
    (a.edge (.free (d.entering v true))).last := by
  apply (h.fan _ (h.incoming v false) (h.incoming v true)).1
  intro e
  have eq := congrArg d.slot (Link.free.inj e)
  rw [d.forward,d.forward] at eq
  contradiction

theorem Valid.two_out (h : a.Valid d m) (v : V W) :
    (a.edge (.free (v,false))).first ≠ (a.edge (.free (v,true))).first :=
  (h.fan (by simp) (h.outgoing v false) (h.outgoing v true)).1

def Three (x y z : Cell) : Prop := x≠y ∧ x≠z ∧ y≠z
theorem Three.directions {z : Cell} (ok : Three x y z) (p : Cell) :
    Three (delta p x) (delta p y) (delta p z) :=
  ⟨fun e => ok.1 (Path.delta_inj e),fun e => ok.2.1 (Path.delta_inj e),
   fun e => ok.2.2 (Path.delta_inj e)⟩

-- A 顶点对所有 v 都有三条边。B 端在 v=none 处只有两条入边，由 two_in 处理。
theorem Valid.threeA (h : a.Valid d m) (v : V W) :
    Three (a.edge (.rigid v)).last (a.edge (.free (v,false))).first
      (a.edge (.free (v,true))).first := by
  have r : (a.edge (.rigid v)).At (a.loc (v,true)) (a.edge (.rigid v)).last :=
    h.tail_at (.rigid v)
  exact ⟨(h.fan (by simp) r (h.outgoing v false)).1,
    (h.fan (by simp) r (h.outgoing v true)).1,h.two_out v⟩

theorem Valid.threeB (h : a.Valid d m) (w : W) :
    Three (a.edge (.rigid (some w))).first
      (a.edge (.free (d.entering (some w) false))).last
      (a.edge (.free (d.entering (some w) true))).last := by
  have r : (a.edge (.rigid (some w))).At (a.loc (some w,false))
      (a.edge (.rigid (some w))).first := h.head_at (.rigid (some w))
  exact ⟨(h.fan (by simp) r (h.incoming (some w) false)).1,
    (h.fan (by simp) r (h.incoming (some w) true)).1,h.two_in _⟩

theorem Valid.doubled (h : a.Valid d m) (order : a.RootOrder) :
    a.double.Valid d (2*m) ∧ a.double.RootOrder ∧
    (∀ e, 2≤(a.double.edge e).len) ∧
    (∀ e, (a.double.edge e).Interior (a.double.edge e).first) :=
  ⟨h.double,order.double h,h.long,fun e => (h.ports e).1⟩

#print axioms Valid.doubled
#print axioms Valid.head_direction
#print axioms Valid.tail_direction
#print axioms Path.Simple.both
#print axioms Valid.threeA
#print axioms Valid.threeB
end Drawing
end RibbonLayout
