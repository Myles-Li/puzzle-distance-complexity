-- SPDX-License-Identifier: MIT
-- 标准行序目标的空格在角落。若起点有解且未完成，两种精确估价平局规则的最坏展开量最多相差一。
import GeoTieFull
import TieGuardRange
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo
open OptimalSearch.AStar.Tie
variable {n N q scale : Nat} {S u : Normal n}

def viaCorner (n : Nat) (p : Pos) : Normal n :=
  (scatter (rowGoal n).1 (rowGoal n).2 p,p)

theorem two_neighbors (edge : RealEdge n u (rowGoal n)) :
    u=viaCorner n ((n:Int)-1,n) ∨ u=viaCorner n (n,(n:Int)-1) := by
  obtain ⟨_,bounds,adj,move,_⟩ := edge_rev edge
  have eq : u=viaCorner n u.2 := Prod.ext move rfl
  simp only [InBoard,Adj,rowGoal] at bounds adj
  have coords : u.2=((n:Int)-1,(n:Int)) ∨ u.2=((n:Int),(n:Int)-1) := by
    rcases adj with one|two
    · right; apply Prod.ext <;> simp only <;> omega
    left; apply Prod.ext <;> simp only <;> omega
  rcases coords with a|b
  · left; exact eq.trans (congrArg _ a)
  right; exact eq.trans (congrArg _ b)

theorem count_neighbors {D : Nat} (opt : Exact (RealEdge n) S (rowGoal n) D)
    (pos : 0<D) {xs ys : List (Normal n)}
    (short : FarList (RealEdge n) S (rowGoal n) D xs)
    (all : IntervalList (RealEdge n) S (rowGoal n) D ys) :
    xs.length+1≤ys.length ∧ ys.length≤xs.length+2 := by
  constructor
  · obtain ⟨k,u,p,step,e⟩ : ∃ k u, Walk (RealEdge n) S k u ∧
        RealEdge n u (rowGoal n) ∧ k+1=D := by
      have w := opt.1
      cases w with
      | root => omega
      | snoc w e => exact ⟨_,_,w,e,rfl⟩
    have last : u≠rowGoal n := by
      intro goal
      rw [goal] at p
      have := opt.2 _ p
      omega
    have free : u∉xs := by
      intro hit
      obtain ⟨a,b,z,_,len,far⟩ := (short.2 _).mp hit
      have := opt.2 _ (z.snoc step)
      omega
    have clean : Distinct (u::xs) := ⟨free,short.1⟩
    apply length_le clean
    intro x hx
    rcases List.mem_cons.mp hx with rfl|old
    · exact (all.2 _).mpr ⟨⟨_,1,p,Walk.snoc .root step,e⟩,last⟩
    obtain ⟨a,b,l,r,len,far⟩ := (short.2 _).mp old
    apply (all.2 _).mpr
    refine ⟨⟨a,b,l,r,len⟩,?_⟩
    intro goal
    rw [goal] at l
    have := opt.2 _ l
    omega
  let z := viaCorner n ((n:Int)-1,n)::viaCorner n (n,(n:Int)-1)::xs
  change ys.length≤z.length
  apply length_le all.1
  intro x hx
  obtain ⟨⟨a,b,l,r,len⟩,diff⟩ := (all.2 _).mp hx
  simp only [z,List.mem_cons]
  by_cases far : 2≤b
  · exact .inr (.inr ((short.2 x).mpr ⟨a,b,l,r,len,far⟩))
  cases r with
  | root => contradiction
  | snoc w step =>
    cases w with
    | root =>
      rcases two_neighbors step with h|h
      · exact .inl h
      exact .inr (.inl h)
    | snoc => omega

end Geo
#print axioms Geo.count_neighbors
