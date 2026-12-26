/-
SPDX-License-Identifier: MIT
原始搜索树按最短解的真前缀计数。直到峰顶的一段，当前盘面唯一确定该前缀。
-/
import TinyNear
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
open Geo.Basin.Mark
namespace Geo.Basin.Tiny
set_option maxHeartbeats 1350000
variable {n k l r p R : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}
open Breadth
variable {L M : List (Normal n)}

theorem Count.relation {X Y : Type} {P : X → Prop} {Q : Y → Prop} {m : Nat}
    (c : Count P m) (R : X → Y → Prop)
    (exists_right : ∀ x, P x → ∃ y, Q y ∧ R x y)
    (exists_left : ∀ y, Q y → ∃ x, P x ∧ R x y)
    (right : ∀ x y y', P x → Q y → Q y' → R x y → R x y' → y=y')
    (left : ∀ x x' y, P x → P x' → Q y → R x y → R x' y → x=x') :
    Count Q m := by
  obtain ⟨f,inj,onto⟩ := c
  have a (i) := (onto _).2 ⟨i,rfl⟩
  let g := fun i => Classical.choose (exists_right _ (a i))
  have b (i) : Q (g i) ∧ R (f i) (g i) :=
    Classical.choose_spec (exists_right _ (a i))
  refine ⟨g,?_,?_⟩
  · intro i j e
    exact inj _ _ (left _ _ _ (a i) (a j) (b i).1 (b i).2 (e.symm ▸ (b j).2))
  intro y
  constructor
  · intro hy
    obtain ⟨x,p,r⟩ := exists_left y hy
    obtain ⟨i,rfl⟩ := (onto _).1 p
    exact ⟨i,right _ _ _ p (b i).1 hy (b i).2 r⟩
  rintro ⟨i,rfl⟩
  exact (b i).1

def Short (L : List (Normal n)) :=
  ∃ x b, Trail n (tiny n) L x ∧ Walk (RealEdge n) x b (rowGoal n) ∧
    L.length+b=2*D n+4 ∧ 0<b

def FirstArm (L : List (Normal n)) := Short L ∧ L.length≤D n

theorem first_arm (big : 3≤n) (left : FirstArm L) (p : Trail n (tiny n) L x) :
    Ray false (tiny n) x ∧ level (tiny n).2=level x.2+↑L.length := by
  obtain ⟨⟨z,b,w,q,len,_⟩,cut⟩ := left
  have eq := w.fixed p
  subst z
  rw [show b=(D n-L.length)+(D n+4) by omega] at q
  obtain ⟨u,tail,rest⟩ := break_at q
  obtain ⟨v,e,finish⟩ := ahead rest
  have pre := p.walk.join tail
  rw [show L.length+(D n-L.length)=D n by omega] at pre
  have center := (launch big pre e finish).1
  have ray := prefix_ray big (corner big) p.walk tail (by omega) center
  have a := level_upper (reverse_path p.walk)
  have b := level_upper (reverse_path tail)
  have cost : level (tiny n).2=level u.2+↑(D n) := by
    rw [corner big,center]
    simp only [rowGoal,level,D]
    omega
  exact ⟨ray,by omega⟩

theorem first_count (big : 3≤n) : Count (FirstArm (n:=n)) (arms n) := by
  have full := (solved big).1
  apply (count_arm big full (corner big)).relation (fun x L => Trail n (tiny n) L x)
  · intro x ray
    obtain ⟨a,b,u,p,q,pos,len⟩ := extend_ray full (corner big) ray
    obtain ⟨list,walk,size⟩ := record p.path
    have reach := p.path.join q.path
    rw [len] at reach
    have ok := walk_full full reach
    have back := return_lap big reach pos
    obtain ⟨e,f,g,h⟩ := laps ok pos
    have tail := q.path.join (Walk.cons e (Walk.cons f (Walk.cons g (Walk.cons h back))))
    exact ⟨list,⟨⟨_,_,walk,tail,by omega,by omega⟩,by omega⟩,walk⟩
  · intro list h
    obtain ⟨x,_,p,_⟩ := h.1
    exact ⟨x,(first_arm big h p).1,p⟩
  · intro x l m _ a b p q
    obtain ⟨spot,lhs⟩ := first_arm big a p
    have rhs := (first_arm big b q).2
    exact ray_unique p q spot.1 lhs (by omega)
  intro _ _ _ _ _ _ p q
  exact p.fixed q

#print axioms first_count
end Geo.Basin.Tiny

