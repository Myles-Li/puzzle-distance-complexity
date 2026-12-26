/-
SPDX-License-Identifier: MIT
将每轴的图案库、最低点覆盖线性冲突和整盘逆序组合后，再对
跨轴的动态重叠价格分摊图案库取最大。适用于求解与长度上界验优。
-/
import LinearConflict
import BeltChecks
open ClearRows Parking OptimalSearch OptimalSearch.Sliding OptimalSearch.Sliding.Hard
namespace Belt
variable {n p b scale : Nat}

local instance eqMix (n : Nat) : DecidableEq (Puzzle n) := decideBoard (labels n) labels_mem

noncomputable def combination (n p scale : Nat)
    (family : Puzzle n → Bool → List (Group (Tile n)))
    (unified : Puzzle n → List (Group (Tile n))) (x : Puzzle n) :=
  max (jointScore n scale (labels n) (goal n p) family x) (library n p unified x)

theorem combined_hard (h : Size n p) (pos : 0<p) (room : 2≤b ∧ 65536*b≤n)
    (positive : 0<scale)
    (family : Puzzle n → Bool → List (Group (Tile n)))
    (unified : Puzzle n → List (Group (Tile n)))
    (axes : ∀ x v, AxisPrice (family x v) v b scale)
    (paid : ∀ x, Allocated (unified x) b scale)
    (next : Puzzle n → List (Puzzle n)) (enum : Enumerates (RealEdge n) next) (prune : Bool) :
    let H := combination n p scale family unified
    EveryRun (RealEdge n) next H scale (start n) (goal n p) prune (countBound n p) ∧
    (∃ d, Exact (RealEdge n) (start n) (goal n p) d) ∧
    (∀ d, Exact (RealEdge n) (start n) (goal n p) d →
       VerifyRuns next H scale (start n) (goal n p) d prune (countBound n p)) := by
  have ok : Admissible (RealEdge n) (combination n p scale family unified) scale (goal n p) := by
    intro x k path
    have one := jointScore_admissible (labels_distinct n) room.1 family axes x k path
    have two : library n p unified x≤scale*k :=
      projected_admissible _ _ _ _ _ paid _ _ path
    unfold combination
    omega
  have low : FitsBound n p b scale (combination n p scale family unified) := by
    intro x k proof
    have one : jointScore n scale (labels n) (goal n p) family x ≤ scale*jointBound n p b x :=
      jointScore_bound (labels_distinct n) room.1 family axes proof
    have two : library n p unified x ≤ scale*jointBound n p b x :=
      weighted_joint proof (unified x) (paid x)
    have joint : combination n p scale family unified x ≤ scale*jointBound n p b x := by
      unfold combination
      omega
    have a := Nat.mul_le_mul_left 32 joint
    rw [Nat.mul_left_comm 32 scale] at a
    rw [Nat.mul_add scale]
    exact Nat.le_trans a (Nat.le_add_right _ _)
  exact all_semantics h pos ⟨by omega,room.2⟩ positive ok low next enum prune

-- 零组时仍得到明确而无需图案库的组合。
theorem empty_price (T : Type) [DecidableEq T] (v : Bool) (b scale : Nat) :
    AxisPrice ([] : List (Group T)) v b scale :=
  ⟨fun _ hi => by contradiction,fun _ => Nat.zero_le _⟩

theorem empty_groups (T : Type) [DecidableEq T] (b scale : Nat) :
    Allocated ([] : List (Group T)) b scale :=
  ⟨fun _ hi => by contradiction,fun _ => Nat.zero_le _⟩

theorem linear_inverse (h : Size n p) (pos : 0<p) (wide : 131072≤n) (prune : Bool) :
    let H := combination n p 1 (fun _ _ => []) (fun _ => [])
    EveryRun (RealEdge n) (neighbors n (labels n)) H 1 (start n) (goal n p) prune (countBound n p) ∧
    (∃ d, Exact (RealEdge n) (start n) (goal n p) d) ∧
    (∀ d, Exact (RealEdge n) (start n) (goal n p) d →
       VerifyRuns (neighbors n (labels n)) H 1 (start n) (goal n p) d prune (countBound n p)) :=
  combined_hard h pos (b:=2) ⟨by decide,by omega⟩ (by decide)
    (fun _ _ => []) (fun _ => [])
    (fun _ v => empty_price _ v _ _) (fun _ => empty_groups _ _ _)
    _ (enumerates n (labels n) labels_mem) prune

#print axioms combined_hard
#print axioms linear_inverse
end Belt
