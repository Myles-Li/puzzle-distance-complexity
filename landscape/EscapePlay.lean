/-
SPDX-License-Identifier: MIT
一条载牌轨迹的各对换位局部执行。相邻起点间让空格沿平行线移动，
尾段完成后再退回。因尾段净置换离开整条平行线，回程不改变目标效果。
-/
import EscapeRail
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin.Exit
set_option maxHeartbeats 1350000
variable {n k l r : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}

variable {axis : Bool} {f : XY → XY}

theorem Trail.play (p : Trail n axis a k f) (size : 5≤n) (ok : Filled n x)
    (atA : x.2=neighbor n axis a) :
    ∃ l, l≤30978*k ∧ Walk (RealEdge n) x l (image f x) := by
  induction p generalizing x with
  | nil => exact ⟨0,by omega,.root⟩
  | @pair a b c k f ha hb hc ab bc line row tail ih =>
    obtain ⟨_,_,one,diff⟩ := neighbor_ok axis size ha
    rw [←atA] at one diff
    have sa : x.2≠a := fun e => diff (congrArg _ e)
    have sb : x.2≠b := fun e => diff ((congrArg _ e).trans line.symm)
    have sc : x.2≠c := fun e => diff ((congrArg _ e).trans (line.trans row).symm)
    let d := md a b+md b c
    have length : 2≤d := by
      have := md_pos ab
      have := md_pos bc
      dsimp only [d]
      omega
    have ac : md a c≤d := md_triangle _ _ _
    have near : md x.2 c≤d+1 := by have := md_triangle x.2 a c; omega
    have near' : md x.2 b≤d+1 := by have := md_triangle x.2 a b; dsimp only [d]; omega
    obtain ⟨h,bound,path⟩ := near_pair size ok ha hb hc sa sb sc ab bc (by omega) near' near
    let y := image (swap b c) (image (swap a b) x)
    have full : Filled n y := walk_full ok path
    have fixed : y.2=neighbor n axis a := by
      simp only [y,image,swap,if_neg sa,if_neg sb,if_neg sc]
      exact atA
    have same := parallel n (line.trans row)
    have clear (v : XY) (geod : md y.2 v+md v (neighbor n axis c)=md y.2 (neighbor n axis c)) :
        side axis v≠side axis c := by
      rw [fixed] at geod
      rw [parallel_safe same.1 geod,←row,←line,←atA]
      exact diff
    have target := (neighbor_ok axis size hc).1
    obtain ⟨z,start,toZ⟩ := travel full target clear
    obtain ⟨l,price,rest⟩ := ih (walk_full full toZ.path) start
    have back := toZ.loop full rest tail.inject (fun _ e => tail.fixes e)
    have dist : md y.2 (neighbor n axis c)≤d := by rw [fixed,same.2]; exact ac
    have cost : h≤30976*d := by omega
    refine ⟨_,?_,path.join back⟩
    change h+(md y.2 (neighbor n axis c)+l+md y.2 (neighbor n axis c))≤30978*(d+k)
    omega

theorem Trail.at_corner (p : Trail n axis a k f) (size : 5≤n)
    (ok : Filled n x) (blank : x.2=(rowGoal n).2) (ha : InBoard n a) (stay : f x.2=x.2) :
    ∃ l, l≤30978*k+8*n ∧ Walk (RealEdge n) x l (image f x) := by
  obtain ⟨y,t,atY,small,toY⟩ := approach axis size ok blank ha
  obtain ⟨l,bound,real⟩ := p.play size (walk_full ok toY.path) atY
  have loop := toY.loop ok real p.inject (fun _ h => h.elim (fun h => p.fixes h)
    (fun h => by rw [h]; exact stay))
  exact ⟨_,by omega,loop⟩

theorem anchored (size : 5≤n) (ok : Solvable n x) (home : x.2=(rowGoal n).2)
    (diff : x≠rowGoal n) : Drop n x (67596*n) := by
  obtain ⟨_,_,i,lead⟩ := choose_lead ok.1 home diff
  obtain ⟨k,_,p,length,stay,eq,y,h,cost,finish,less⟩ := make_plan size ok home lead
  obtain ⟨l,price,real⟩ := p.at_corner size ok.1 home (ok.1.1.labeled i) stay
  exact ⟨y,l+h,by omega,real.join finish,by omega⟩

theorem linear (size : 5≤n) (ok : Solvable n x) (diff : x≠rowGoal n) :
    Drop n x (67596*n) := by
  by_cases home : x.2=(rowGoal n).2
  · exact anchored size ok home diff
  exact (unanchored size ok home).enlarge (by omega)

#print axioms Trail.play
#print axioms linear
end Geo.Basin.Exit
