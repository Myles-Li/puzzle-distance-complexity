-- SPDX-License-Identifier: MIT
import LoomLaw
open Belt ClearRows Parking OptimalSearch
namespace Loom
variable {T : Type} {d : Data T} {n h l q m a b e r t : Nat}
    {x y z : Box T} {A u w c : Int}

theorem PathCost.last (p : PathCost d x y m a) : Solid d.n y := by
  obtain ⟨_,_,_,_,s⟩ := p
  exact s

theorem PathCost.add (p : PathCost d x y m a) (v : PathCost d y z l b)
    (time : h ≤ m+l) (loss : e ≥ a+b) : PathCost d x z h e := by
  obtain ⟨i,_,f,_,_⟩ := p
  obtain ⟨j,_,g,_,s⟩ := v
  exact ⟨i+j,by omega,f.join g,by omega,s⟩

theorem blank_walk (p : Walk (RealEdge n) x l y) :
    y.2.2 ≤ x.2.2 + (l:Int) := by
  induction p with
  | root => simp
  | snoc _ e ih =>
    have a := e.2.2.1
    unfold Adj at a
    omega

theorem to_path (p : Paid d x y l b e) : PathCost d x y 0 (2*b) := by
  obtain ⟨i,_,path,loss⟩ := p.path
  exact ⟨i,Nat.zero_le i,path,loss,p.solid⟩

theorem lap_long (s : Slot u w c) (l : LaneOK d A u w) (ok : Solid d.n x)
    (blank : x.2=(A,u)) (rdy : Ready d A u w x) (size : u+(r:Int)≤w) :
    ∃ y, PathCost d x y r 8 ∧ y.2=(A,u+1) ∧
      (∀ i, y.1 i=lap A u w c (x.1 i)) ∧ Ready d A (u+1) (w-1) y := by
  have left := s.left
  have right := s.right
  obtain ⟨p,pay,b,h⟩ := Belt.cross s l ok blank rdy
  obtain ⟨y,q,b',h'⟩ := corner (r:=A) pay.solid b (.inr ⟨rfl,by omega⟩)
    (l.cell (by omega) (by omega)) (Guard_return s l rdy h)
    (l.cell (by omega) (by omega)) (.inr rfl)
  have act : ∀ i, y.1 i = lap A u w c (x.1 i) := by
    intro i; rw [h',h]; rfl
  obtain ⟨k,_,path,bill⟩ := pay.path
  have reach := blank_walk path
  rw [blank,b] at reach
  have paid : PathCost d x p r 6 := ⟨k,by simp only at reach; omega,path,bill,pay.solid⟩
  refine ⟨y,paid.add (to_path q) (by omega) (by decide),b',act,?_⟩
  intro i; rw [act]; exact good_lap s (rdy i)

theorem paired (s : Room u w c) (l : LaneOK d A u w) (ok : Solid d.n x)
    (blank : x.2=(A,u)) (rdy : Ready d A u w x) (size : u+(r:Int)≤w) :
    ∃ y, PathCost d x y r 16 ∧ y.2=(A,u+2) ∧
      (∀ i, y.1 i=pair A u w c (x.1 i)) ∧ Ready d A (u+2) (w-2) y := by
  obtain ⟨p,e,b,h,g⟩ := lap_long s.one l ok blank rdy size
  obtain ⟨y,f,b',k,w'⟩ := cycle s.two l.inner e.last b g
  rw [show u+1+1=u+2 by omega] at b' w'
  rw [show w-1-1=w-2 by omega] at w'
  refine ⟨y,e.add (to_path f) (by omega) (by decide),b',?_,w'⟩
  intro i; rw [k,h]; rfl

theorem run_to (s : Scale d.L d.R r) (ln : LaneOK d A d.L d.R)
    (p : Pick r) (f : T → XY) (ok : Solid d.n x) (blank : x.2=(A,d.L+2*t))
    (rdy : Ready d A (d.L+2*t) (d.R-2*t) x)
    (start : ∀ i, x.1 i = sim A d.L d.R p t (f i)) (count : Nat) (room : t+count≤31*r) :
    ∃ y, PathCost d x y (count*r) (count*16) ∧ y.2=(A,d.L+2*((t+count:Nat):Int)) ∧
      (∀ i, y.1 i = sim A d.L d.R p (t+count) (f i)) ∧
      Ready d A (d.L+2*((t+count:Nat):Int)) (d.R-2*((t+count:Nat):Int)) y := by
  induction count with
  | zero => exact ⟨x,⟨0,by simp,.root,by simp,ok⟩,blank,start,rdy⟩
  | succ count ih =>
    obtain ⟨y,pay,b,v,ready⟩ := ih (by omega)
    have lane : LaneOK d A (d.L+2*((t+count:Nat):Int)) (d.R-2*((t+count:Nat):Int)) :=
      ⟨ln.top,ln.bottom,ln.outerL,ln.outerR,by omega,by omega⟩
    obtain ⟨z,q,c,u,zr⟩ := paired (r:=r) (s.fits p (t:=t+count) (by omega)) lane
      pay.last b ready (by have := s.wide; omega)
    have c1 : d.L+2*((t+count:Nat):Int)+2=d.L+2*((t+(count+1):Nat):Int) := by omega
    have c2 : d.R-2*((t+count:Nat):Int)-2=d.R-2*((t+(count+1):Nat):Int) := by omega
    rw [c1] at c zr
    rw [c2] at zr
    refine ⟨z,pay.add q (by rw [Nat.succ_mul]; exact Nat.le_refl _) (by omega),c,?_,zr⟩
    intro i
    rw [u i,v i,Nat.add_succ,sim_next]

theorem Scale.still {L R : Int} (s : Scale L R r) (p : Pick r) {a : Int} {v : XY}
    (left : 1<L) (h : ¬Zone a v) (b : t≤31*r) : sim a L R p t v=v := by
  induction t with
  | zero => rw [sim_zero]
  | succ t ih =>
    rw [sim_next,ih (by omega)]
    have k := s.fits p b
    have := k.left
    have := k.right
    rcases v with ⟨x,y⟩
    simp only [Zone] at h
    by_cases c : x=a-1
    · subst x; rw [pair_c k,if_neg (by omega),if_neg (by omega)]
    by_cases q : x=a
    · subst x
      rw [pair_a k]
      repeat first | rfl | omega | split
    by_cases u : x=a+1
    · subst x; rw [pair_b k]
      repeat first | rfl | omega | split
    exact pair_other q c u

#print axioms run_to
end Loom

