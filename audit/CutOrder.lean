-- SPDX-License-Identifier: MIT
-- 用秩将任意投影的输入重排成最高位递增，有效变量在前。无排序假设。
import CutIdle
set_option maxHeartbeats 1500000
namespace LiteralLength
variable {f g : Nat → Nat} {i j n m s : Nat} {F : Field}

theorem sum_strict (hi : i<n) (point : f i<g i) (others : ∀ j, j<n → f j≤g j) :
    sum n f<sum n g := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sum,sum]
    by_cases h : i=n
    · subst i
      have a := sum_le (n:=n) (f:=f) (g:=g) (fun j hj => others j (by omega))
      omega
    have a := ih (by omega) (fun j hj => others j (by omega))
    have b := others n (by omega)
    omega

def rank (n : Nat) (f : Nat → Nat) (i : Nat) := sum n (fun j => if f j<f i then 1 else 0)

theorem rank_lt (hi : i<n) (lt : f i<f j) : rank n f i<rank n f j := by
  unfold rank
  apply sum_strict hi
  · simp [lt]
  intro z _
  dsimp only
  split <;>split <;>omega

theorem rank_range (f : Nat → Nat) (hi : i<n) : rank n f i<n := by
  have e : rank n f i<sum n (fun _ => 1) :=
    sum_strict hi (by simp) (fun j _ => by split <;> decide)
  rwa [const,Nat.mul_one] at e

theorem rank_inj (h : Injective n f) : Injective n (rank n f) := by
  intro i j hi hj eq
  by_cases a : f i<f j
  · have := rank_lt hi a;omega
  by_cases b : f j<f i
  · have := rank_lt hj b;omega
  exact h _ _ hi hj (by omega)
theorem onto (h : Injective n f) (valid : ∀ i, i<n → f i<n)
    (hi : i<n) : ∃ j, j<n ∧ f j=i := by
  by_cases p : ∃ j, j<n ∧ f j=i
  · exact p
  have off (j : Nat) (hj : j<n) : f j≠i := fun q => p ⟨_,hj,q⟩
  let shrink (j : Nat) := if f j<i then f j else f j-1
  have into (j : Nat) (hj : j<n) : shrink j<n-1 := by
    have a := valid j hj
    have b := off j hj
    dsimp only [shrink];split <;>omega
  have inj : Injective n shrink := by
    intro x y hx hy eq
    have a := off x hx
    have b := off y hy
    apply h x y hx hy
    dsimp only [shrink] at eq
    split at eq <;> split at eq <;>omega
  have := pigeon inj into
  omega

def key (F : Field) (s i : Nat) := if leading F i s=0 then s+i+1 else leading F i s

theorem key_inj (F : Field) (s n : Nat) : Injective n (key F s) := by
  intro i j _ _ h
  by_cases eq : i=j
  · exact eq
  have a := leading_le F i s
  have b := leading_le F j s
  have e := lead_diff (F:=F) (s:=s) eq
  unfold key at h
  split at h <;>split at h <;>omega

def activeCount (F : Field) (s m : Nat) :=
  sum m (fun i => if key F s i≤s then 1 else 0)

theorem active_bound (F : Field) (s m : Nat) : activeCount F s m≤m := by
  have c : activeCount F s m ≤ sum m (fun _ => 1) :=
    sum_le (fun i _ => by split <;>decide)
  rwa [const,Nat.mul_one] at c

theorem active_iff (hi : i<m) :
    rank m (key F s) i<activeCount F s m ↔ 0<leading F i s := by
  have a := leading_le F i s
  unfold activeCount rank
  constructor
  · intro lt
    by_cases e : leading F i s=0
    · have big : s<key F s i := by simp [key,e];omega
      have h := Nat.not_le_of_lt lt
      apply False.elim
      apply h
      apply sum_le
      intro j _
      dsimp only
      split <;>split <;>omega
    omega
  intro p
  have small : key F s i≤s := by rw [key,if_neg (by omega)];exact a
  apply sum_strict hi
  · simp [small]
  intro j _
  dsimp only
  split <;>split <;>omega

end LiteralLength
#print axioms LiteralLength.active_iff
#print axioms LiteralLength.onto
