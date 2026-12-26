/-
SPDX-License-Identifier: MIT
把主线三行带实例接入不依赖计步上界的求解和验优定理。
验优端输入的是任意最短解，其长度是上界，终点仍是行序目标。
-/
import BeltResult
import Universal
open ClearRows Parking OptimalSearch OptimalSearch.Sliding OptimalSearch.Sliding.Hard
namespace Belt
variable {n p b scale D : Nat} {H : Puzzle n → Nat}

local instance eqPuzzle (n : Nat) : DecidableEq (Puzzle n) := decideBoard (labels n) labels_mem

theorem all_semantics (h : Size n p) (pos : 0<p) (room : 1≤b ∧ 65536*b≤n)
    (positive : 0<scale) (adm : Admissible (RealEdge n) H scale (goal n p))
    (fits : FitsBound n p b scale H) (next : Puzzle n → List (Puzzle n))
    (enum : Enumerates (RealEdge n) next) (prune : Bool) :
    EveryRun (RealEdge n) next H scale (start n) (goal n p) prune (countBound n p) ∧
    (∃ d, Exact (RealEdge n) (start n) (goal n p) d) ∧
    (∀ d, Exact (RealEdge n) (start n) (goal n p) d →
       VerifyRuns next H scale (start n) (goal n p) d prune (countBound n p)) := by
  obtain ⟨j,sol⟩ := reach h
  let out : Fin (countBound n p) → Puzzle n := fun t => last n p t
  have small (i) : ∃ k, Strict (RealEdge n) H scale (cutoff n p) (start n) k (out i) :=
    strict h pos room positive fits i
  obtain ⟨_,path⟩ := strict h pos room positive fits 0
  have hard := every_run enum adm positive sol (lower h) path.first prune out (many h)
    small (indices _) (index_fresh _)
  rw [index_size] at hard
  refine ⟨hard,exists_exact sol,?_⟩
  intro d opt
  have positiveD : 0<d := by
    have bound := Nat.mul_le_mul_left scale (lower h d opt.1)
    have := path.first
    by_cases e : d=0
    · rw [e,Nat.mul_zero] at bound; omega
    · omega
  have checks := every_verify enum adm positive positiveD opt (lower h d opt.1)
    prune out (many h) small (indices _) (index_fresh _)
  rwa [index_size] at checks

theorem explicit_verifiers (big : 65536≤n) (mult : 8 ∣ n) :
    let p := n/4096
    let b := n/65536
    ∃ d, Exact (RealEdge n) (start n) (goal n p) d ∧
      ∀ prune, VerifyRuns (neighbors n (labels n)) (jointBound n p b)
        1 (start n) (goal n p) d prune (countBound n p) := by
  let p := n/4096
  have h : Size n p := ⟨big,mult,by omega⟩
  have cp : 0<p := by omega
  have room : 1≤n/65536 ∧ 65536*(n/65536)≤n := by omega
  have fits : FitsBound n p (n/65536) 1 (jointBound n p (n/65536)) := by
    intro _ _ _
    rw [Nat.one_mul]
    exact Nat.le_add_right _ _
  have every := all_semantics h cp room (by decide)
    (Q_admissible n (n/65536) (labels_distinct n) (goal n p)) fits _ (enumerates n (labels n) labels_mem)
  obtain ⟨d,opt⟩ := (every true).2.1
  exact ⟨d,opt,fun prune => (every prune).2.2 d opt⟩

#print axioms all_semantics
#print axioms explicit_verifiers
end Belt
