-- SPDX-License-Identifier: MIT
import GridBasins

/-!
只允许查询补全串的真实最短步数。已知维数、底价和全部规则，
唯一未知量是固定的隐藏串。若算法可读取显式题面，下面的下界不适用。
-/
namespace Grid.Valley
open PuzzleLogic SwitchCost
variable {m k : Nat}

abbrev Query (m : Nat) := Bits (TripleSize m)

inductive Strategy (m : Nat) : Nat → Type where
  | done {k : Nat} (w : Query m) : Strategy m k
  | ask {k : Nat} (w : Query m) (next : Nat → Strategy m k) : Strategy m (k+1)

def blind (K : Nat) (w : Query m) := K+2*(noise w+1)

theorem miss_target (K : Nat) {t : Bits m} {w : Query m} (ne : decode w ≠ t) :
    answer K t w = blind K w := by rw [answer,value,paid ne]; rfl

theorem zero_cost (K : Nat) (t : Bits m) (w : Query m) :
    answer K t w = K ↔ w = copies t := by
  rw [← unique,answer]
  omega

namespace Strategy

def run (f : Query m → Nat) : {k : Nat} → Strategy m k → Query m
  | _,.done w => w
  | _,.ask w next => run f (next (f w))

def tests (K : Nat) : {k : Nat} → Strategy m k → List (Bits m)
  | _,.done w => [decode w]
  | _,.ask w next => decode w :: tests K (next (blind K w))

def wins (K : Nat) (d : Strategy m k) (t : Bits m) : Bool :=
  decide (answer K t (d.run (answer K t)) = K)

theorem solves (K : Nat) (d : Strategy m k) (t : Bits m) :
    d.wins K t = true ↔ d.run (answer K t) = copies t := by
  rw [wins,decide_eq_true_eq,zero_cost]

theorem trace (K : Nat) (d : Strategy m k) :
    (d.tests K).length ≤ k+1 ∧ ∀ t, d.wins K t = true → t ∈ d.tests K := by
  induction d with
  | done w =>
    refine ⟨by simp [tests],?_⟩
    intro t h
    rw [solves,run] at h
    simp [tests,h]
  | ask w next ih =>
    refine ⟨?_,?_⟩
    · simp only [tests,List.length_cons]
      exact Nat.succ_le_succ (ih _).1
    intro t h
    rw [tests,List.mem_cons]
    by_cases hit : decode w=t
    · exact .inl hit.symm
    right
    rw [solves,run,miss_target K hit] at h
    exact (ih _).2 t ((solves _ _ _).mpr h)

theorem lower (K : Nat) (d : Strategy m k) (ok : ∀ t, d.wins K t = true) :
    2^m ≤ k+1 := by
  obtain ⟨size,yes⟩ := trace K d
  rw [← words_size]
  exact Nat.le_trans ((words_list m).1.shorter (fun t _ => yes t (ok t))) size

def scan (K : Nat) (backup : Bits m) : (xs : List (Bits m)) → Strategy m xs.length
  | [] => .done (copies backup)
  | x::xs => .ask (copies x) (fun s =>
      if s=K then .done (copies x) else scan K backup xs)

theorem scan_ok (K : Nat) (backup : Bits m) (xs : List (Bits m)) (t : Bits m)
    (seen : t = backup ∨ t ∈ xs) : (scan K backup xs).wins K t = true := by
  rw [solves]
  induction xs with
  | nil =>
    have h := seen.resolve_right (List.not_mem_nil _)
    rw [h]; rfl
  | cons x xs ih =>
    rw [scan,run]
    by_cases hit : answer K t (copies x) = K
    · rw [if_pos hit,run]
      exact (zero_cost _ _ _).mp hit
    rw [if_neg hit]
    have ne : t ≠ x := fun e => hit ((zero_cost _ _ _).mpr (congrArg copies e.symm))
    exact ih (seen.imp_right (fun mem => (List.mem_cons.mp mem).resolve_left ne))

theorem sharp (m K : Nat) : ∃ d : Strategy m (2^m-1), ∀ t, d.wins K t = true := by
  obtain ⟨xs,⟨_,all⟩,size⟩ := outside (zeros m)
  rw [← size]
  refine ⟨scan K (zeros m) xs,fun t => scan_ok _ _ _ _ ?_⟩
  by_cases eq : t = zeros m
  · exact .inl eq
  exact .inr ((all _).mpr eq)

#print axioms trace
#print axioms lower
#print axioms sharp
end Strategy
end Grid.Valley
