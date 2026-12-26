/-
SPDX-License-Identifier: MIT
把三循环的精确区间体积接入两种精确估价 A* 的可执行平局程序。
普通规则在弹出目标时终止，另一规则在同键中立即选目标。
-/
import TinyAtlas
import TieRange
import TieGuardRange
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
open Geo.Basin.Mark
namespace Geo.Basin.Tiny
set_option maxHeartbeats 1350000
variable {n k l r p R : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}
open OptimalSearch.AStar.Tie Breadth

variable {X : Type} {P : X → Prop} {m scale : Nat}

theorem Count.le (a : Count P m) (b : Count P n) : m≤n := by
  obtain ⟨f,inj,e⟩ := a
  obtain ⟨g,_,r⟩ := b
  have ex (i) : ∃ j, g j=f i := (r _).1 ((e _).2 ⟨i,rfl⟩)
  let h := fun i => Classical.choose (ex i)
  have dec (i) : g (h i)=f i := Classical.choose_spec (ex i)
  apply Ink.distinct_bound (fun i => (h i).val) (fun i => (h i).isLt)
  intro i j same
  exact inj i j ((dec i).symm.trans ((congrArg g (Fin.ext same)).trans (dec j)))

theorem Count.unique (a : Count P m) (b : Count P n) : m=n :=
  Nat.le_antisymm (a.le b) (b.le a)

theorem Count.from_list {xs : List X} (ok : Distinct xs) (h : ∀ x, x∈xs ↔ P x) :
    Count P xs.length := by
  refine ⟨xs.get,Front.get_unique ok,fun x => ⟨?_,?_⟩⟩
  · intro hx
    exact List.get_of_mem ((h _).2 hx)
  rintro ⟨i,rfl⟩
  exact (h _).1 (List.get_mem _ _ i.isLt)

theorem exact_spectrum (big : 3≤n) (pos : 0<scale) (k : Nat) :
    Counts (adjacent n) (exactH (RealEdge n) (rowGoal n) scale) scale
      (tiny n) (rowGoal n) (4*n-4) k ↔
        4*n-4≤k ∧ k+1≤boards n := by
  have opt := exact_solution big
  have ret := returns_of_reverse (fun _ _ e => edge_rev e) opt.1
  obtain ⟨xs,h,q⟩ := OptimalSearch.AStar.Tie.range (standard_edges n) ret opt pos
  have c := Count.from_list h.1 h.2
  have full := c.union (Count.single (rowGoal n)) (fun _ a b => a.2 b)
  have same : Count (Interval (n:=n)) (xs.length+1) := by
    apply full.matching
    intro y
    constructor
    · intro i
      by_cases same : y=rowGoal n
      · exact .inr same
      exact .inl ⟨i,same⟩
    rintro (a|rfl)
    · exact a.1
    exact ⟨_,0,opt.1,.root,rfl⟩
  have size := same.unique (exact_interval big)
  rw [show 4*n-4=2*D n+4 by unfold D;omega,q]
  omega

def near1 (n : Nat) := Belt.next (rowGoal n) (upAt (rowGoal n).2)
def near2 (n : Nat) := Belt.next (rowGoal n) (leftAt (rowGoal n).2)

theorem neighbors (big : 3≤n) :
    Count (RealEdge n (rowGoal n)) 2 ∧
    ∀ y, RealEdge n (rowGoal n) y → Interval y := by
  have ok := goal_full (show 0<n by omega)
  have solid : Belt.Solid n (rowGoal n) := ok
  have up := solid.take (show InBoard n (upAt (rowGoal n).2) by simp [InBoard,upAt,rowGoal];omega)
    (.inr ⟨rfl,.inr (by simp [upAt])⟩)
  have left := solid.take (show InBoard n (leftAt (rowGoal n).2) by simp [InBoard,leftAt,rowGoal];omega)
    (.inl ⟨rfl,.inr (by simp [leftAt])⟩)
  have forms (y : Normal n) (e : RealEdge n (rowGoal n) y) : y=near1 n ∨ y=near2 n := by
    have adj := e.2.2.1
    have inside := e.2.1
    simp only [rowGoal,InBoard,Adj] at adj inside
    rcases adj with a|a
    · right
      apply landed e
      exact Prod.ext a.1.symm (by simp [leftAt,rowGoal];omega)
    left
    apply landed e
    exact Prod.ext (by simp [upAt,rowGoal];omega) a.1.symm
  have dif : near1 n≠near2 n := by
    intro eq
    have e : upAt (rowGoal n).2=leftAt (rowGoal n).2 := congrArg Prod.snd eq
    have := congrArg Prod.fst e
    simp [upAt,leftAt] at this
    omega
  constructor
  · have c := (Count.single (near1 n)).union (Count.single (near2 n))
      (fun _ a b => dif (a.symm.trans b))
    apply c.matching
    intro y
    refine ⟨forms y,?_⟩
    rintro (rfl|rfl)
    · exact up.1
    exact left.1
  intro y e
  apply ends_in big
  right
  refine ⟨?_,by simp,1,.snoc .root e,?_⟩
  · rcases forms _ e with rfl|rfl <;>
      simp [near1,near2,Belt.next,Quad,rowGoal,upAt,leftAt] <;> omega
  rcases forms _ e with rfl|rfl
  · exact up_level _
  exact left_level _

def Close (x : Normal n) := x=rowGoal n ∨ RealEdge n (rowGoal n) x

theorem guarded_spectrum (big : 3≤n) (pos : 0<scale) (k : Nat) :
    GuardCount (adjacent n) (exactH (RealEdge n) (rowGoal n) scale) scale
      (tiny n) (rowGoal n) (4*n-4) k ↔
        4*n-4≤k ∧ k+2≤boards n := by
  have opt := exact_solution big
  have ret := returns_of_reverse (fun _ _ e => edge_rev e) opt.1
  obtain ⟨xs,h,q⟩ := guard_range (standard_edges n) ret opt pos (by omega)
  have c := Count.from_list h.1 h.2
  obtain ⟨two,paths⟩ := neighbors big
  have near : Count (Close (n:=n)) 3 := by
    apply (Count.single (rowGoal n)).union two
    intro y same e
    subst y
    have := delta e
    omega
  have full := c.union near (by
    rintro y ⟨a,b,w,_,d,f⟩ (rfl|edge)
    · have := opt.2 _ w
      omega
    have := opt.2 _ (.snoc w (edge_rev edge))
    omega)
  have same : Count (Interval (n:=n)) (xs.length+3) := by
    apply full.matching
    intro y
    constructor
    · rintro ⟨a,b,w,t,e⟩
      by_cases high : 2≤b
      · exact Or.inl ⟨a,b,w,t,e,high⟩
      right
      have alt : b=0 ∨ b=1 := by omega
      rcases alt with rfl|rfl
      · cases t;exact Or.inl rfl
      cases t with
      | snoc p g => cases p;exact Or.inr (edge_rev g)
    rintro (⟨a,b,w,t,e,_⟩|rfl|g)
    · exact ⟨a,b,w,t,e⟩
    · exact ⟨_,0,opt.1,.root,rfl⟩
    exact paths _ g
  have size := same.unique (exact_interval big)
  rw [show 4*n-4=2*D n+4 by unfold D;omega,q]
  omega

#print axioms exact_spectrum
#print axioms guarded_spectrum
end Geo.Basin.Tiny
