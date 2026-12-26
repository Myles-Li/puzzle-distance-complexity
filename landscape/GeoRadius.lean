/-
SPDX-License-Identifier: MIT
在目标球内保留精确值，其余状态只减去一个计价单位。
一致性仍成立。球半径至少一时，目标的每个前驱估价精确。
-/
import GeoDistant
import GeoEarlyTie
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.AStar.Early
namespace Geo
set_option maxHeartbeats 1100000
variable {X : Type} {E : X → X → Prop} {u v t : X} {L d r n b : Nat}

def cut (L b d : Nat) := if d≤b then L*d else L*d-1

theorem cut_upper (L b d : Nat) : cut L b d≤L*d := by
  unfold cut
  split
  · exact Nat.le_refl _
  exact Nat.sub_le _ _

theorem cut_error (pos : 0<L) (far : b<d) : cut L b d+1=L*d := by
  have := Nat.mul_pos pos (show 0<d by omega)
  rw [cut,if_neg (by omega)]
  omega

theorem cut_mono (L b : Nat) {a d : Nat} (le : a≤d+1) :
    cut L b a ≤ cut L b d + L := by
  have step := Nat.mul_le_mul_left L le
  rw [Nat.mul_succ] at step
  unfold cut
  by_cases e : a≤b
  · rw [if_pos e]
    split
    · omega
    have hm := Nat.mul_le_mul_left L (show a≤d by omega)
    by_cases z : L=0
    · simp [z]
    omega
  rw [if_neg e]
  split
  · exact Nat.le_trans (Nat.sub_le _ _) step
  have := Nat.zero_le (L*d)
  omega

def cutMD (n L b : Nat) (v : Normal n) := cut L b (score n v)
noncomputable def cutExact (E : X → X → Prop) (t : X) (L b : Nat) (x : X) :=
  cut L b (Relative.distance E t x)

theorem cutExact_adm (E : X → X → Prop) (t : X) (L b : Nat) :
    Admissible E (cutExact E t L b) L t := fun _ _ w =>
  Nat.le_trans (cut_upper _ _ _) (Nat.mul_le_mul_left L ((Relative.distance_exact w).2 _ w))

theorem cutExact_lip (rev : ∀ ⦃u v⦄, E u v → E v u) (t : X) (L b : Nat) :
    ∀ u v, E u v → cutExact E t L b u ≤ cutExact E t L b v+L := by
  intro u v edge
  have cmp := Relative.top_consistent rev t 1 0 edge
  simp only [Relative.top,Nat.sub_zero,Nat.one_mul] at cmp
  exact cut_mono _ _ cmp

theorem cutExact_last (E : X → X → Prop) (t : X) (L : Nat) (one : 1≤b) :
    Last E t (cutExact E t L b) L := by
  intro v ne e
  have d := exact_last E t 1 v ne e
  simp only [AStar.Tie.exactH,Nat.one_mul] at d
  rw [cutExact,d,cut,if_pos one,Nat.mul_one]

theorem cutMD_adm (n L b : Nat) :
    Admissible (RealEdge n) (cutMD n L b) L (rowGoal n) := fun _ _ w =>
  Nat.le_trans (cut_upper _ _ _) (Nat.mul_le_mul_left L (score_le w))

theorem cutMD_lip (n L b : Nat) :
    ∀ u v, RealEdge n u v → cutMD n L b u ≤ cutMD n L b v+L :=
  fun _ _ e => cut_mono _ _ (score_step e)

theorem score_positive (x : Normal n) (e : RealEdge n x (rowGoal n)) : score n x=1 := by
  have high := score_le (Walk.snoc .root e)
  obtain ⟨_,_,near,move,i,hit⟩ := e
  have land : (rowGoal n).1 i=x.2 := by rw [move]; simp [scatter,hit]
  have lower : 1≤weight (rowGoal n) x i := by
    rw [weight,land,hit,md]
    unfold ClearRows.Adj at near
    omega
  have one := sum_subset (weight (rowGoal n) x) (a:=[i]) (b:=labels n) ⟨by simp,trivial⟩
    (fun j _ => complete_labels n j)
  rw [List.map_cons,total,List.map_nil,total,Nat.add_zero] at one
  exact Nat.le_antisymm high (Nat.le_trans lower one)

theorem cutMD_last (n L : Nat) (one : 1≤b) :
    Last (RealEdge n) (rowGoal n) (cutMD n L b) L := by
  intro v _ e
  rw [cutMD,score_positive v e,cut,if_pos one,Nat.mul_one]

#print axioms cutExact_lip
#print axioms cutMD_last
end Geo
