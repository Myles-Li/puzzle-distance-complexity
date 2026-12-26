/-
SPDX-License-Identifier: MIT
空格不在位时，直接将应在空格处的牌与它对换以严格降分。
若奇偶性要求再换一对，则用不增分的归位换位补偿。最后只剩空格与一块牌时另证。
-/
import EscapeMoves
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin.Exit
set_option maxHeartbeats 1350000
variable {n k l r : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}

def Drop (n : Nat) (x : Normal n) (budget : Nat) :=
  ∃ y k, k≤budget ∧ Walk (RealEdge n) x k y ∧ score n y<score n x

theorem Drop.enlarge {b c : Nat} (p : Drop n x b) (le : b≤c) : Drop n x c := by
  obtain ⟨y,k,s,path,rise⟩ := p
  exact ⟨y,k,Nat.le_trans s le,path,rise⟩

theorem swapped_blank (x : Normal n) (t : XY) : (swapBlank x t).2=t := by
  simp [swapBlank,image,swap]

theorem take_home (ok : Filled n x) (belongs : (rowGoal n).1 i=x.2) :
    score n (swapBlank x (x.1 i))<score n x := by
  let y := swapBlank x (x.1 i)
  have away := ok.1.apart i
  have rest (j : Number n) (ne : j≠i) :
      weight (rowGoal n) x j=weight (rowGoal n) y j := by
    have off : x.1 j≠x.1 i := fun h => ne (ok.1.unique _ _ h)
    simp [y,swapBlank,image,weight,swap,off,ok.1.apart j]
  have charge := Belt.transfer (weight (rowGoal n) x) (weight (rowGoal n) y)
    (labels n) (clean_labels n) i (complete_labels n i) rest
  have zero : weight (rowGoal n) y i=0 := by
    simp [y,weight,swapBlank,image,swap,away,belongs,md]
  have cost : 0<weight (rowGoal n) x i := by
    rw [weight,belongs]
    by_cases h : 0<md x.2 (x.1 i)
    · exact h
    exact False.elim (away (by unfold md at h; exact Prod.ext (by omega) (by omega)))
  change score n x+weight (rowGoal n) y i=score n y+weight (rowGoal n) x i at charge
  change score n y<score n x
  omega

-- 全部尚未归位的牌都以当前空格为目标时，只剩一次与目标空格的交换。
theorem final_exchange (ok : Filled n x) (gt : Filled n (rowGoal n))
    (none : ¬ ∃ j, x.1 j≠(rowGoal n).1 j ∧ (rowGoal n).1 j≠x.2) :
    swapBlank x (rowGoal n).2=rowGoal n := by
  refine Prod.ext ?_ (swapped_blank x _)
  funext i
  have away := ok.1.apart i
  by_cases same : x.1 i=(rowGoal n).1 i
  · have top : x.1 i≠(rowGoal n).2 := same.symm ▸ gt.1.apart i
    simp only [swapBlank,image,swap,if_neg away,if_neg top]
    exact same
  have goal : (rowGoal n).1 i=x.2 := Classical.byContradiction (fun e => none ⟨i,same,e⟩)
  have put : x.1 i=(rowGoal n).2 := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨j,e⟩ := gt.2 _ (ok.1.labeled i) bad
    have diff : x.1 j≠(rowGoal n).1 j := by
      intro yes
      have ji := ok.1.unique j i (yes.trans e)
      subst j
      exact same yes
    exact none ⟨j,diff,e.symm ▸ away⟩
  simp only [swapBlank,image,swap,if_neg away,if_pos put,goal]


theorem no_lone_swap (gt : Filled n (rowGoal n)) (ox : Solvable n x)
    (path : Walk (RealEdge n) x k y) (home : y.2=(rowGoal n).2)
    (ha : InBoard n a) (hb : InBoard n b) (ne : a≠b)
    (final : image (swap a b) y=rowGoal n) : False := by
  obtain ⟨ok,j,solve⟩ := ox
  exact single_impossible (walk_full ok path) gt ((reverse_path path).join solve)
    home ha hb ne final

theorem at_most_three (large : 5≤n) (ox : Solvable n x)
    (off : x.2≠(rowGoal n).2) (target : InBoard n t) (st : x.2≠t)
    (scorePos : 0<score n x)
    (endgame : swapBlank (swapBlank x t) (rowGoal n).2 = rowGoal n) :
    Drop n x (5984*n) := by
  have gt := goal_full (show 0<n by omega)
  let y := swapBlank x (rowGoal n).2
  have exactScore : score n (rowGoal n)<score n x := by rw [zero_score]; exact scorePos
  by_cases last : t=(rowGoal n).2
  · subst t
    have done : y=rowGoal n := by
      have e : swapBlank y (rowGoal n).2=y := by
        have : y.2=(rowGoal n).2 := swapped_blank _ _
        unfold swapBlank
        rw [this]
        refine Prod.ext ?_ (swap_same _ _)
        exact funext (fun _ => swap_same _ _)
      exact e.symm.trans endgame
    have ha : InBoard n (1,1) := by simp [InBoard]; omega
    have hb : InBoard n (1,2) := by simp [InBoard]; omega
    have ca : (rowGoal n).2≠((1:Int),(1:Int)) := by simp [rowGoal]; omega
    have cb : (rowGoal n).2≠((1:Int),(2:Int)) := by simp [rowGoal]; omega
    obtain ⟨l,small,q|q⟩ := jump large ox.1 target off ha hb ca cb (by simp)
    · rw [show swapBlank x (rowGoal n).2=y by rfl,done] at q
      exact ⟨_,l,small,q,exactScore⟩
    have back : image (swap (1,1) (1,2)) (image (swap (1,1) (1,2)) y)=rowGoal n := by
      rw [←done]
      refine Prod.ext ?_ (swap_twice _ _ _)
      exact funext (fun _ => swap_twice _ _ _)
    have fin : (image (swap (1,1) (1,2)) y).2=(rowGoal n).2 := by
      simp [image,done,swap,ca,cb]
    exact False.elim (no_lone_swap gt ox q fin ha hb (by simp) back)
  have goal : image (swap x.2 t) y=rowGoal n := by
    have act (z : XY) : swap x.2 t (swap x.2 (rowGoal n).2 z)=
        swap t (rowGoal n).2 (swap x.2 t z) := by
      rw [swap_conjugate]
      simp [swap,off.symm,Ne.symm last]
    have eq : image (swap x.2 t) y=swapBlank (swapBlank x t) (rowGoal n).2 := by
      unfold swapBlank
      rw [show (image (swap x.2 t) x).2=t by simp [image,swap]]
      exact Prod.ext (funext (fun _ => act _)) (act _)
    exact eq.trans endgame
  obtain ⟨l,small,q|q⟩ := jump large ox.1 gt.1.blank off ox.1.1.blank target off.symm (Ne.symm last) st
  · exact False.elim (no_lone_swap gt ox q (swapped_blank _ _) ox.1.1.blank target st goal)
  exact ⟨_,l,small,goal ▸ q,exactScore⟩


theorem unanchored (large : 5≤n) (ox : Solvable n x) (off : x.2≠(rowGoal n).2) :
    Drop n x (5984*n) := by
  have gt := goal_full (show 0<n by omega)
  obtain ⟨i,belongs⟩ := gt.2 _ ox.1.1.blank off
  let t := x.1 i
  let y := swapBlank x t
  have ht := ox.1.1.labeled i
  have st := Ne.symm (ox.1.1.apart i)
  have gain : score n y<score n x := take_home ox.1 belongs
  have ok : Filled n y := abstract_filled ox.1 ox.1.1.blank ht
  by_cases remain : ∃ j, y.1 j≠(rowGoal n).1 j ∧ (rowGoal n).1 j≠y.2
  · obtain ⟨j,wrong,away⟩ := remain
    obtain ⟨v,atHome⟩ := ok.2 _ (gt.1.labeled j) away
    have other : y.2=t := swapped_blank _ _
    have ta := Ne.symm (ok.1.apart j)
    have tb := Ne.symm away
    rw [other] at ta tb
    obtain ⟨l,s,q|q⟩ := jump large ox.1 ht st (ok.1.labeled j) (gt.1.labeled j) ta tb wrong
    · exact ⟨y,l,s,q,gain⟩
    exact ⟨repair y j,l,s,q,Nat.lt_of_le_of_lt (repair_score ok wrong atHome) gain⟩
  exact at_most_three large ox off ht st (by omega) (final_exchange ok gt remain)

#print axioms unanchored
end Geo.Basin.Exit
