/-
SPDX-License-Identifier: MIT
选中同一块载牌反复做归位换位。等分步不改变其有向坐标，
其离目标的距离恰增加本次步长，故全部等分步的步长和不超过棋盘直径。
-/
import EscapeAxis
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin.Exit
set_option maxHeartbeats 1350000
variable {n k l r : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}

variable {axis rev : Bool}

structure Pivot (axis rev : Bool) (i : Number n) (x y : Normal n) : Prop where
  good : Filled n y
  home : y.2=x.2
  gain : score n y≤score n x
  diff : x.1 i≠y.1 i
  form : image (swap (x.1 i) (y.1 i)) x=y
  flat : score n y=score n x → side axis (x.1 i)=side axis (y.1 i) ∧
    Lead axis rev i y ∧ md (y.1 i) ((rowGoal n).1 i)=
      md (x.1 i) ((rowGoal n).1 i)+md (x.1 i) (y.1 i)

theorem exact_charge (ok : Filled n x) (ne : i≠j)
    (fromJ : (rowGoal n).1 j=x.1 i) (toI : (repair x j).1 i=x.1 j) :
    score n x+md (x.1 j) ((rowGoal n).1 i)=
    score n (repair x j)+md (x.1 i) ((rowGoal n).1 i)+md (x.1 i) (x.1 j) := by
  have rest (v : Number n) (vi : v≠i) (vj : v≠j) :
      weight (rowGoal n) x v=weight (rowGoal n) (repair x j) v := by
    have away : x.1 v≠(rowGoal n).1 j := fun e => vi (ok.1.unique _ _ (e.trans fromJ))
    rw [weight,weight,repair_other ok vj away]
  have eq := transfer_pair (weight (rowGoal n) x) (weight (rowGoal n) (repair x j)) ne rest
  have zero : weight (rowGoal n) (repair x j) j=0 := by simp [weight,repair_hit,md]
  rw [zero,Nat.add_zero] at eq
  change score n x+weight (rowGoal n) (repair x j) i=
    score n (repair x j)+weight (rowGoal n) x i+weight (rowGoal n) x j at eq
  unfold weight at eq
  rw [toI,fromJ,md_symm ((rowGoal n).1 i) (x.1 j),md_symm ((rowGoal n).1 i) (x.1 i)] at eq
  exact eq


theorem pivot (size : 0<n) (ok : Filled n x) (blank : x.2=(rowGoal n).2)
    (p : Lead axis rev i x) : ∃ y, Pivot axis rev i x y := by
  have gt := goal_full size
  have away := ok.1.apart i
  rw [blank] at away
  obtain ⟨j,fromJ⟩ := gt.2 _ (ok.1.labeled i) away
  have ahead := p.ahead
  have ne : i≠j := by
    intro e
    subst j
    rw [fromJ] at ahead
    omega
  have diff : x.1 i≠x.1 j := fun e => ne (ok.1.unique _ _ e)
  have wrong : x.1 j≠(rowGoal n).1 j := by rw [fromJ]; exact Ne.symm diff
  have toI : (repair x j).1 i=x.1 j := by simp [repair,image,swap,diff,fromJ]
  have full := abstract_filled ok (ok.1.labeled j) (gt.1.labeled j)
  refine ⟨repair x j,full,?_,repair_score ok wrong fromJ.symm,?_,?_,?_⟩
  · simp [repair,image,swap,fromJ,Ne.symm (ok.1.apart i),Ne.symm (ok.1.apart j)]
  · rw [toI]
    exact diff
  · rw [toI,show swap (x.1 i) (x.1 j)=swap (x.1 j) (x.1 i) by exact funext (swap_comm _ _)]
    unfold repair
    rw [fromJ]
  intro eq
  have charge := exact_charge ok ne fromJ toI
  have dist : md (x.1 j) ((rowGoal n).1 i)=
      md (x.1 i) ((rowGoal n).1 i) + md (x.1 i) (x.1 j) := by omega
  have least : level axis rev (x.1 i)≤level axis rev (x.1 j) := by
    by_cases lit : level axis rev (x.1 j)<level axis rev ((rowGoal n).1 j)
    · exact p.first j lit
    rw [fromJ] at lit
    omega
  have line := same_line ahead least dist
  have equal : level axis rev ((repair x j).1 i)=level axis rev (x.1 i) := by
    rw [toI]
    unfold level
    rw [line]
  refine ⟨by rw [toI]; exact line,⟨by rw [equal]; exact ahead,?_⟩,by rw [toI]; exact dist⟩
  intro v lit
  by_cases e : v=i
  · subst v
    exact Int.le_refl _
  by_cases f : v=j
  · subst v
    rw [repair_hit] at lit
    omega
  have free : x.1 v≠(rowGoal n).1 j := fun h => e (ok.1.unique _ _ (h.trans fromJ))
  have other := repair_other ok f free
  rw [other] at lit
  rw [equal,other]
  exact p.first v lit

#print axioms pivot
end Geo.Basin.Exit
