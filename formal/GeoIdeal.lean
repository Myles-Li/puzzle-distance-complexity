-- SPDX-License-Identifier: MIT
import GeoForced

/-!
在曼哈顿下界上再取最大。估价在一个立方阶目标球内精确，
球外至多低一个定点数单位，并且在曼哈顿和本已精确处完全不改。
-/
open Parking OptimalSearch Belt.Reversed OptimalSearch.AStar.Early
namespace Geo
set_option maxHeartbeats 800000
variable {n N L k r b d : Nat} {S v : Normal n}

noncomputable def careful (n L b : Nat) (v : Normal n) :=
  max (L*score n v) (cutExact (RealEdge n) (rowGoal n) L b v)

theorem careful_good (n L b : Nat) :
    Admissible (RealEdge n) (careful n L b) L (rowGoal n) ∧
    Smooth n L (careful n L b) ∧ Last (RealEdge n) (rowGoal n) (careful n L b) L := by
  have adm : Admissible (RealEdge n) (careful n L b) L (rowGoal n) := by
    intro v k w
    exact Nat.max_le.mpr ⟨(Nat.mul_le_mul_left _ (score_le w)),cutExact_adm _ _ _ b v k w⟩
  refine ⟨adm,?_,?_⟩
  · intro x y e
    have u := Nat.mul_le_mul_left L (score_step e)
    rw [Nat.mul_succ] at u
    have z := cutExact_lip (E:=RealEdge n) (fun _ _ h => edge_rev h) (rowGoal n) L b x y e
    unfold careful
    omega
  · intro v _ e
    have u := adm v 1 (.snoc .root e)
    rw [Nat.mul_one] at u
    have m := Nat.le_max_left (L*score n v) (cutExact (RealEdge n) (rowGoal n) L b v)
    change L*score n v≤careful n L b v at m
    rw [score_positive v e,Nat.mul_one] at m
    exact Nat.le_antisymm u m

theorem careful_error (pos : 0<L) (opt : Exact (RealEdge n) v (rowGoal n) d) (b : Nat) :
    L*score n v≤careful n L b v ∧
    (if d≤b ∨ score n v=d then careful n L b v=L*d
      else careful n L b v+1=L*d) := by
  have low := score_le opt.1
  have upper := Nat.mul_le_mul_left L low
  unfold careful cutExact
  rw [distance_value opt]
  refine ⟨Nat.le_max_left _ _,?_⟩
  split
  · rename_i h
    rcases h with e|e
    · rw [cut,if_pos e]; exact Nat.max_eq_right upper
    rw [e]; exact Nat.max_eq_left (cut_upper _ _ _)
  · rename_i h
    have err := cut_error pos (show b<d by omega)
    have less := Nat.mul_lt_mul_of_pos_left (show score n v<d by omega) pos
    rw [Nat.max_eq_right (by omega)]
    exact err

theorem Family.ideal (data : Family n k N r S) (many : 0<N) (pos : 0<L) (bnd : b≤r+1) :
    Forced n N L (score n S+2) S (careful n L b) := by
  obtain ⟨ad,s,t⟩ := careful_good n L b
  apply data.force many pos ad s t
  intro v route far
  have h := (careful_error pos route.2.2.2.1 b).2
  rw [if_neg (by omega)] at h
  omega

theorem radius_gap (big : 512≤n) :
    let q := n/256
    let N := Belt.fact q ^ q
    2^(inputBits n)≤N^6193152 ∧ ∃ S, Family n 1 N (depth q) S ∧
      Forced n N 1 (score n S+2) S (score n) ∧
      ∀ L b, 0<L → b≤depth q+1 → Forced n N L (score n S+2) S (careful n L b) := by
  obtain ⟨S,data,raw⟩ := exact_gap big
  exact ⟨bit_growth big,S,data,raw,fun _ _ => data.ideal (positive _)⟩

#print axioms careful_good
#print axioms careful_error
#print axioms radius_gap
end Geo
