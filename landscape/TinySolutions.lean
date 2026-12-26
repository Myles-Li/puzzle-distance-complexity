/-
SPDX-License-Identifier: MIT
在三循环盘例中，把每一条最短解与其达到峰值时的盘面一一配对。
附五阶单盘精确次数和精确估价下两种 A* 平局制度所能实现的全部次数。
-/
import TinyLists
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
open Geo.Basin.Mark
namespace Geo.Basin.Tiny
set_option maxHeartbeats 1350000
variable {n k l r p R : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}
open Breadth OptimalSearch.AStar.Tie
variable {L M : List (Normal n)} {scale : Nat}

def Solution (L : List (Normal n)) :=
  Trail n (tiny n) L (rowGoal n) ∧ L.length=4*n-4

def Through (x : Normal n) (L : List (Normal n)) :=
  ∃ a b, Trail n (tiny n) a x ∧ Trail n x b (rowGoal n) ∧
    a.length=D n ∧ b.length=D n+4 ∧ a++b=L

theorem through_possible (big : 3≤n) (h : summit x) : ∃ L, Through x L := by
  obtain ⟨ok,center,p⟩ := to_top big h
  obtain ⟨e,f,g,r⟩ := laps ok center
  have back := return_lap big p center
  have q := Walk.cons e (Walk.cons f (Walk.cons g (Walk.cons r back)))
  obtain ⟨a,pre,len⟩ := record p
  obtain ⟨b,post,count⟩ := record q
  exact ⟨_,a,b,pre,post,len,count,rfl⟩

theorem through_iff (big : 3≤n) :
    Solution L ↔ ∃ x, summit x ∧ Through x L := by
  constructor
  · rintro ⟨p,len⟩
    obtain ⟨a,b,x,pre,post,size,app⟩ := p.cut (D n) (by unfold D;omega)
    have add := congrArg List.length app
    rw [List.length_append] at add
    have eq : b.length=D n+4 := by unfold D at *;omega
    have w := pre.walk
    have v := post.walk
    rw [size] at w
    rw [eq] at v
    obtain ⟨u,e,tail⟩ := ahead v
    have center := (launch big w e tail).1
    exact ⟨x,summit_intro big w center,a,b,pre,post,size,eq,app⟩
  rintro ⟨x,_,a,b,p,q,size,eq,rfl⟩
  refine ⟨p.join q,?_⟩
  rw [List.length_append,size,eq]
  unfold D
  omega

theorem same_head {X : Type} {a b c d : List X} (h : a++b=c++d) (len : a.length=c.length) :
    a=c := by
  induction a generalizing c with
  | nil => cases c <;> simp at len ⊢
  | cons x a ih =>
    cases c with
    | nil => simp at len
    | cons y c =>
      simp only [List.cons_append,List.cons.injEq,List.length_cons] at h len
      rw [h.1,ih h.2 (by omega)]

theorem same_peak (p : Through x L) (q : Through y L) : x=y := by
  obtain ⟨a,b,w,_,s,_,left⟩ := p
  obtain ⟨c,d,v,_,t,_,right⟩ := q
  have eq := same_head (left.trans right.symm) (s.trans t.symm)
  subst c
  exact w.fixed v

theorem same_trace (big : 3≤n) (h : summit x) (p : Through x L) (q : Through x M) : L=M := by
  obtain ⟨a,b,w,r,s,i,left⟩ := p
  obtain ⟨c,d,v,t,o,j,right⟩ := q
  obtain ⟨_,spot,path⟩ := to_top big h
  have level_eq : level (tiny n).2=level x.2+(a.length:Int) := by
    rw [corner big,spot,s]
    simp only [level,rowGoal,D]
    omega
  have eq1 := ray_unique w v h.1 level_eq (s.trans o.symm)
  have eq2 := tail_unique big path r t i j
  rw [←left,←right,eq1,eq2]

theorem exact_paths (big : 3≤n) : Count (Solution (n:=n)) (peaks n) := by
  obtain ⟨f,inj,e⟩ := count_summit big
  have top (i) := (e _).2 ⟨i,rfl⟩
  let q := fun i => Classical.choose (through_possible big (top i))
  have h (i) : Through (f i) (q i) := Classical.choose_spec (through_possible big (top i))
  refine ⟨q,?_,?_⟩
  · intro i j same
    exact inj i j (same_peak (h i) (same.symm ▸ h j))
  intro L
  rw [through_iff big]
  constructor
  · rintro ⟨x,u,v⟩
    obtain ⟨i,rfl⟩ := (e _).1 u
    exact ⟨i,same_trace big u (h i) v⟩
  rintro ⟨i,rfl⟩
  exact ⟨f i,top i,h i⟩

theorem five (pos : 0<scale) :
    Count (nearest (n:=5)) 8 ∧ Count (summit (n:=5)) 20 ∧
    Count (Solution (n:=5)) 20 ∧ Count (Interval (n:=5)) 198 ∧
    (∀ k, Counts (adjacent 5) (exactH (RealEdge 5) (rowGoal 5) scale) scale
      (tiny 5) (rowGoal 5) 16 k ↔ 16≤k ∧ k≤197) ∧
    (∀ k, GuardCount (adjacent 5) (exactH (RealEdge 5) (rowGoal 5) scale) scale
      (tiny 5) (rowGoal 5) 16 k ↔ 16≤k ∧ k≤196) := by
  have a : peaks 5=20 := by simp [peaks,lane]
  have b : boards 5=198 := by simp [boards,arms,peaks,lane]
  obtain ⟨first,top,all⟩ := size_five
  refine ⟨first,top,by rw [←a];exact exact_paths (by decide),all,?_,?_⟩
  · intro k
    have t := exact_spectrum (n:=5) (by decide) pos k
    rw [b,show 4*5-4=16 by decide] at t
    rw [t]
    omega
  intro k
  have t := guarded_spectrum (n:=5) (by decide) pos k
  rw [b,show 4*5-4=16 by decide] at t
  rw [t]
  omega

#print axioms exact_paths
#print axioms five
end Geo.Basin.Tiny
