/-
SPDX-License-Identifier: MIT
沿一条有向坐标轴，从仍需正向移动的牌中选当前位置最靠后的牌。
把其当前格的原主归位。若总曼哈顿和不变，这块被选中的牌只能沿垂直于该轴的直线移动。
-/
import BasinTrace
import EscapeLoose
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin.Exit
set_option maxHeartbeats 1350000
variable {n k l r : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}

variable {axis rev : Bool}

def side (axis : Bool) (v : XY) := if axis then v.1 else v.2

def level (axis rev : Bool) (v : XY) :=
  if rev then -side axis v else side axis v

theorem md_bound (ha : InBoard n a) (hb : InBoard n b) : md a b≤2*n := by
  unfold InBoard at ha hb
  unfold md
  omega

theorem md_pos (ne : a≠b) : 0<md a b := by
  unfold md
  apply Classical.byContradiction
  intro no
  exact ne (Prod.ext (by omega) (by omega))

theorem level_bound (axis rev : Bool) (ha : InBoard n a) : level axis rev a≤(n:Int) := by
  cases axis <;> cases rev <;> simp only [level,side,InBoard] at * <;> omega

theorem axis_of_ne (h : a≠b) : ∃ axis rev, level axis rev a<level axis rev b := by
  by_cases left : a.1<b.1
  · exact ⟨true,false,left⟩
  by_cases right : b.1<a.1
  · exact ⟨true,true,show -a.1< -b.1 by omega⟩
  by_cases down : a.2<b.2
  · exact ⟨false,false,down⟩
  by_cases up : b.2<a.2
  · exact ⟨false,true,show -a.2< -b.2 by omega⟩
  exact False.elim (h (Prod.ext (by omega) (by omega)))

structure Lead (axis rev : Bool) (i : Number n) (x : Normal n) : Prop where
  ahead : level axis rev (x.1 i)<level axis rev ((rowGoal n).1 i)
  first : ∀ j, level axis rev (x.1 j)<level axis rev ((rowGoal n).1 j) →
    level axis rev (x.1 i)≤level axis rev (x.1 j)

theorem choose_lead (ok : Filled n x) (home : x.2=(rowGoal n).2) (diff : x≠rowGoal n) :
    ∃ axis rev i, Lead axis rev i x := by
  obtain ⟨v,wrong⟩ : ∃ i, x.1 i≠(rowGoal n).1 i := by
    apply Classical.byContradiction
    intro bad
    exact diff (Prod.ext (funext fun i => Classical.byContradiction fun e => bad ⟨i,e⟩) home)
  obtain ⟨p,r,less⟩ := axis_of_ne wrong
  let u := (labels n).filter
    (fun i => decide (level p r (x.1 i)<level p r ((rowGoal n).1 i)))
  have mem (i : Number n) : i∈u ↔ level p r (x.1 i)<level p r ((rowGoal n).1 i) :=
    ⟨fun h => of_decide_eq_true (List.mem_filter.mp h).2,
     fun h => List.mem_filter.mpr ⟨complete_labels n i,decide_eq_true h⟩⟩
  have nonempty : u≠[] := by
    have h := (mem v).mpr less
    intro e
    rw [e] at h
    contradiction
  obtain ⟨i,mi,low⟩ := Ink.choose_top (fun j => ((n:Int)-level p r (x.1 j)).natAbs) nonempty
  refine ⟨p,r,i,(mem i).mp mi,?_⟩
  intro j h
  have le := low j ((mem j).mpr h)
  have hi := level_bound p r (ok.1.labeled i)
  have hj := level_bound p r (ok.1.labeled j)
  omega

-- 若从 b 到 c 的最短折线经过 a，且 c 在 a 正向，b 又不在 a 反向，则 a,b 在同一截线上。
theorem same_line (lead : level axis rev a<level axis rev c)
    (next : level axis rev a≤level axis rev b)
    (flat : md b c=md a c+md a b) : side axis a=side axis b := by
  cases axis <;> cases rev <;> simp [level,side,md] at * <;> omega

#print axioms choose_lead
#print axioms same_line
end Geo.Basin.Exit
