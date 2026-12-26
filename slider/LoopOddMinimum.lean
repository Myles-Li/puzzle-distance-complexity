-- SPDX-License-Identifier: MIT
import LoopOddTables

/-!
奇数阶可达盘的精确间隔。若两张按格表在一个实格不同，
则它们至少有三格不同。另给出任意双表的可变格清单。
-/
namespace LoopLock.Odd
open Choice PuzzleLogic
variable {n : Int} {P Q U V T : Board} {p q : Cell} {a : SlideCore.Cell}

def active (n : Int) (U V : Board) :=
  ((cells n.toNat n.toNat).filter fun p => decide (U p≠V p)).map point

theorem active_length (n : Int) (U V : Board) :
    (active n U V).length=ThreeWay.differences n U V := by
  rw [active,List.length_map]
  rfl

theorem active_iff (u : BoardPerm n U) (v : BoardPerm n V) :
    a∈active n U V ↔ extend n U a≠extend n V a := by
  rw [active,List.mem_map]
  constructor
  · rintro ⟨p,m,rfl⟩ e
    obtain ⟨r,d⟩ := List.mem_filter.mp m
    have hp := (mem_board _ _).mp r
    rw [inject _ hp,inject _ hp] at e
    exact (of_decide_eq_true d) (point_inj (u.valid _ hp) (v.valid _ hp) e)
  intro e
  have valid : inside n (raw a) :=
    Classical.byContradiction fun z => e ((dead U z).trans (dead V z).symm)
  rw [live _ valid,live _ valid] at e
  exact ⟨raw a,List.mem_filter.mpr ⟨(mem_board _ _).mpr valid,
    decide_eq_true (fun r => e (congrArg point r))⟩,rfl⟩

theorem possible_perm (h : Possible n U) : BoardPerm n U := by
  obtain ⟨_,_,_,t,_⟩ := h
  exact t.1

theorem pair_minimum (pos : 0<n) (odd : n%2=1)
    (a : Possible n U) (b : Possible n V) (hp : inside n p) (diff : U p≠V p) :
    3≤ThreeWay.differences n U V := by
  have u := possible_perm a
  have v := possible_perm b
  have e : extend n U (point p)≠extend n V (point p) := by
    rw [inject _ hp,inject _ hp]
    exact fun z => diff (point_inj (u.valid _ hp) (v.valid _ hp) z)
  obtain ⟨y,z,py,pz,yz,ey,ez⟩ :=
    three (regular pos odd a) (regular pos odd b) (extended_perm u) (extended_perm v) e
  obtain ⟨K,a₁,ok₁⟩ := omit ((active_iff u v).mpr e)
  obtain ⟨L,a₂,ok₂⟩ := omit (ok₁ y (Ne.symm py) ((active_iff u v).mpr ey))
  obtain ⟨M,a₃,_⟩ := omit (ok₂ z (Ne.symm yz) (ok₁ z (Ne.symm pz) ((active_iff u v).mpr ez)))
  rw [←active_length]
  omega

#print axioms active_iff
#print axioms pair_minimum

end LoopLock.Odd
