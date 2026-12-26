-- SPDX-License-Identifier: MIT
-- 每次计数按不同局面进行。B k 可随 k 任意变化，只在真值处要求它小。
import Init
namespace Shortlists
variable {X : Type}

def below (d : X → Nat) (k : Nat) (l : List X) :=
  (l.filter fun x => decide (d x ≤ k)).length

theorem countFacts (d : X → Nat) (k : Nat) (l : List X) :
    below d k l ≤ l.length ∧
    (below d k l = l.length ↔ ∀ x, x ∈ l → d x ≤ k) := by
  induction l with
  | nil => simp [below]
  | cons x l ih =>
    have c : below d k (x::l) = if d x ≤ k then below d k l + 1 else below d k l := by
      by_cases h : d x ≤ k <;> simp [below,h]
    rw [c, List.length_cons]
    by_cases b : d x ≤ k
    · rw [if_pos b]
      constructor
      · omega
      · rw [Nat.succ.injEq, ih.2]
        simp [b]
    · rw [if_neg b]
      constructor
      · omega
      · constructor
        · intro eq
          omega
        · intro all
          exact False.elim (b (all x (List.mem_cons_self _ _)))

-- 只问「至少 j 个吗」，一直问到 q+1 为止。
def Test (q a b : Nat) :=
  ¬ (q+1 ≤ a) ∧ ∀ j : Nat, 1 ≤ j → j ≤ q+1 → (j ≤ a ↔ j ≤ b)

theorem decode {q a b : Nat} (h : b ≤ a) : Test q a b ↔ a ≤ q ∧ b = a := by
  constructor
  · rintro ⟨small,compare⟩
    by_cases pos : 1 ≤ a
    · have t := (compare a pos (by omega)).mp (Nat.le_refl _)
      omega
    · omega
  · rintro ⟨u,rfl⟩
    exact ⟨by omega, fun _ _ _ => Iff.rfl⟩

def Pass (d : X → Nat) (B : Nat → List X) (q k : Nat) :=
  Test q (B k).length (below d k (B k))

theorem first {d : X → Nat} {B : Nat → List X} {q D : Nat}
    (top : ∀ x, d x ≤ D)
    (witness : ∀ k, k < D → ∃ x, x ∈ B k ∧ k < d x)
    (small : (B D).length ≤ q) :
    Pass d B q D ∧ ∀ k, Pass d B q k → D ≤ k := by
  constructor
  · have facts := countFacts d D (B D)
    exact (decode facts.1).mpr ⟨small, facts.2.mpr (fun x _ => top x)⟩
  · intro k hk
    have facts := countFacts d k (B k)
    have all := facts.2.mp ((decode facts.1).mp hk).2
    by_cases lt : k < D
    · obtain ⟨x,hx,n⟩ := witness k lt
      exact False.elim (Nat.not_le_of_gt n (all x hx))
    · omega

-- 由全部小阈值的并行答案得到指定阈值，无需名单随上限单调变化。
theorem threshold {d : X → Nat} {B : Nat → List X} {q D K : Nat}
    (top : ∀ x, d x ≤ D)
    (witness : ∀ k, k < D → ∃ x, x ∈ B k ∧ k < d x)
    (small : (B D).length ≤ q) :
    D ≤ K ↔ ∃ k, k ≤ K ∧ Pass d B q k := by
  obtain ⟨p,h⟩ := first top witness small
  exact ⟨fun t => ⟨D,t,p⟩, fun ⟨k,le,u⟩ => Nat.le_trans (h k u) le⟩

#print axioms countFacts
#print axioms decode
#print axioms first
#print axioms threshold
end Shortlists
