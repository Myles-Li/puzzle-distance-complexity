/-
SPDX-License-Identifier: MIT
把真实滑块的四个空格方向逐项实现为可执行后继表，证明无遗漏或额外边。
牌的坐标函数与空格坐标使用 models/Projection.lean 的类型。
-/
import Projection
import PatternCost
import BothSearch
open ClearRows Parking
namespace OptimalSearch
namespace Sliding
set_option maxHeartbeats 600000

variable {T : Type}

def dirs (z : Pos) : List Pos :=
  [(z.1-1,z.2),(z.1+1,z.2),(z.1,z.2-1),(z.1,z.2+1)]

theorem directions (z w : Pos) : w∈dirs z ↔ Adj z w := by
  rcases z with ⟨r,c⟩
  rcases w with ⟨x,y⟩
  simp [dirs,Adj]
  omega

def onBoard (n : Nat) (z : Pos) :=
  decide (1≤z.1 ∧ z.1≤(n:Int) ∧ 1≤z.2 ∧ z.2≤(n:Int))

theorem inside_iff (n : Nat) (z : Pos) : onBoard n z = true ↔ InBoard n z := by
  simp [onBoard,InBoard]

variable [DecidableEq T]

def properB (n : Nat) (labels : List T) (x : Box T) :=
  onBoard n x.2 && labels.all (fun i =>
    onBoard n (x.1 i) && decide (x.1 i≠x.2) &&
      labels.all (fun j => decide (x.1 i=x.1 j → i=j)))

theorem proper_iff (n : Nat) (labels : List T) (complete : ∀ i, i∈labels) (x : Box T) :
    properB n labels x = true ↔ Proper n x.1 x.2 := by
  simp only [properB,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,onBoard,InBoard]
  constructor
  · rintro ⟨valid,rest⟩
    refine ⟨valid,fun i => (rest i (complete i)).1.1,fun i => (rest i (complete i)).1.2,?_⟩
    exact fun i j => (rest i (complete i)).2 j (complete j)
  · intro good
    exact ⟨good.blank,fun i _ => ⟨⟨good.labeled i,good.apart i⟩,fun j _ => good.unique i j⟩⟩

def neighbors (n : Nat) (labels : List T) (x : Box T) : List (Box T) :=
  if properB n labels x then
    ((dirs x.2).filter (fun z => onBoard n z && decide (z∈labels.map x.1))).map
      (fun z => (scatter x.1 x.2 z,z))
  else []

theorem enumerates (n : Nat) (labels : List T) (complete : ∀ i, i∈labels) :
    Enumerates (RealEdge n) (neighbors n labels) := by
  intro x y
  unfold neighbors
  by_cases ok : properB n labels x=true
  · rw [if_pos ok]
    have proper := (proper_iff n labels complete x).mp ok
    constructor
    · intro member
      obtain ⟨z,hz,eq⟩ := List.mem_map.mp member
      obtain ⟨adj,hfilter⟩ := List.mem_filter.mp hz
      simp only [Bool.and_eq_true] at hfilter
      obtain ⟨inb,present⟩ := hfilter
      obtain ⟨i,_,atZ⟩ := List.mem_map.mp (of_decide_eq_true present)
      subst y
      exact ⟨proper,(inside_iff _ _).mp inb,(directions _ _).mp adj,rfl,i,atZ⟩
    · rintro ⟨_,valid,adj,sw,i,atY⟩
      apply List.mem_map.mpr
      refine ⟨y.2,List.mem_filter.mpr ⟨(directions _ _).mpr adj,?_⟩,Prod.ext sw.symm rfl⟩
      simp only [Bool.and_eq_true]
      exact ⟨(inside_iff _ _).mpr valid,decide_eq_true (List.mem_map.mpr ⟨i,complete i,atY⟩)⟩
  · rw [if_neg ok]
    exact ⟨fun h => by contradiction,fun e => False.elim (ok ((proper_iff n labels complete x).mpr e.1))⟩

-- 逐标签比较，避免把函数相等交给不可执行的选择公理。
def decideBoard (labels : List T) (complete : ∀ i, i∈labels) : DecidableEq (Box T) :=
  fun x y =>
    if k : x.2=y.2 ∧ ∀ i, i∈labels → x.1 i=y.1 i then
      isTrue (Prod.ext (funext (fun i => k.2 i (complete i))) k.1)
    else isFalse (fun e => k (by subst y; exact ⟨rfl,fun _ _ => rfl⟩))

theorem simulated (n : Nat) :
    Simulates (RealEdge n) (project (T:=T)) (rule n) := simulate n

theorem projected_admissible (n b scale : Nat) (goal : Box T)
    (groups : Box T → List (Group T)) (ok : ∀ x, Allocated (groups x) b scale) :
    Admissible (RealEdge n) (fun x =>
      total ((groups x).map (projected project (rule n) x goal))) scale goal :=
  dynamic_admissible (simulated n) goal groups ok

#print axioms enumerates
#print axioms decideBoard
#print axioms projected_admissible
end Sliding
end OptimalSearch
