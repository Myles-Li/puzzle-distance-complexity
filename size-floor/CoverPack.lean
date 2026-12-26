-- SPDX-License-Identifier: MIT
-- 用显式列表计数。列表可有重复，证明无需判断两个局面是否相等。
import CoverDefs

namespace Coverage

variable {X : Type}

-- 直接沿列表归纳，使整条计数证明也不需要命题外延性。
private theorem joinLength (xs ys : List X) :
    (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil => exact (Nat.zero_add ys.length).symm
  | cons x xs ih =>
    exact (congrArg Nat.succ ih).trans (Nat.succ_add xs.length ys.length).symm

private theorem joinRight (xs : List X) {ys : List X} {y : X}
    (h : y ∈ ys) : y ∈ xs ++ ys := by
  induction xs with
  | nil => exact h
  | cons x xs ih => exact List.Mem.tail x ih

-- 从列表中去掉指定元素的一次出现，其他值都保留。
private theorem dropOne {x : X} {xs : List X} (hx : x ∈ xs) :
    ∃ ys : List X, ys.length + 1 = xs.length ∧
      ∀ y, y ∈ xs → y ≠ x → y ∈ ys := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil x hx)
  | cons a xs ih =>
    cases hx with
    | head =>
      refine ⟨xs, rfl, ?_⟩
      intro y hy ne
      cases hy with
      | head => exact False.elim (ne rfl)
      | tail _ h => exact h
    | tail _ h =>
      obtain ⟨ys, len, keep⟩ := ih h
      refine ⟨a :: ys, congrArg Nat.succ len, ?_⟩
      intro y hy ne
      cases hy with
      | head => exact List.Mem.head ys
      | tail _ m => exact List.Mem.tail a (keep y m ne)

-- 前 N 项互异且全在列表中。删去最后一项的像，便可对前 N−1 项归纳。
private theorem listed (f : Nat → X) (N : Nat) (xs : List X)
    (inj : ∀ i j, i < N → j < N → f i = f j → i = j)
    (mem : ∀ i, i < N → f i ∈ xs) : N ≤ xs.length := by
  induction N generalizing xs with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨ys, len, keep⟩ := dropOne (mem n (Nat.lt_succ_self n))
    rw [← len]
    apply Nat.succ_le_succ
    refine ih ys (fun i j hi hj => inj i j (Nat.lt_succ_of_lt hi)
      (Nat.lt_succ_of_lt hj)) ?_
    intro i hi
    have h := Nat.lt_succ_of_lt hi
    exact keep (f i) (mem i h) (fun eq =>
      Nat.ne_of_lt hi (inj i n h (Nat.lt_succ_self n) eq))

-- 对中心逐一取出半径 r 内的局面列表并拼接。重叠只会使上界变宽。
private theorem mergeBalls {e : X → X → Prop} {r b : Nat}
    (hubs : List X)
    (size : ∀ x : X, ∃ l : List X, l.length ≤ b ∧
      ∀ y k, k ≤ r → Path e x y k → y ∈ l) :
    ∃ xs : List X, xs.length ≤ hubs.length * b ∧
      ∀ x, x ∈ hubs → ∀ y k, k ≤ r → Path e x y k → y ∈ xs := by
  induction hubs with
  | nil =>
    exact ⟨[], Nat.zero_le _, fun x hx => False.elim (List.not_mem_nil x hx)⟩
  | cons a hubs ih =>
    obtain ⟨xs, len, seen⟩ := ih
    obtain ⟨ys, bound, found⟩ := size a
    refine ⟨xs ++ ys, ?_, ?_⟩
    · rw [joinLength, List.length_cons, Nat.succ_mul]
      exact Nat.add_le_add len bound
    · intro x hx y k hk path
      cases hx with
      | head => exact joinRight xs (found y k hk path)
      | tail _ h => exact List.mem_append_of_mem_left ys (seen x h y k hk path)

-- 上界 b 可来自统一度数，也可利用各游戏独有的移动规则。
theorem packAt {X : Type} {ok : X → Prop} {e : X → X → Prop} {b r N : Nat}
    {hubs : List X} (many : Many ok N) (cover : Covers ok e hubs r)
    (size : ∀ x : X, ∃ l : List X, l.length ≤ b ∧
      ∀ y k, k ≤ r → Path e x y k → y ∈ l) :
    N ≤ hubs.length * b := by
  obtain ⟨f, good, inj⟩ := many
  obtain ⟨xs, bound, seen⟩ := mergeBalls hubs size
  refine Nat.le_trans (listed f N xs inj ?_) bound
  intro i hi
  obtain ⟨h, member, k, hk, path⟩ := cover (f i) (good i hi)
  exact seen h member (f i) k hk path

theorem pack {X : Type} {ok : X → Prop} {e : X → X → Prop} {d r N : Nat}
    {hubs : List X} (many : Many ok N) (cover : Covers ok e hubs r)
    (size : ∀ x : X, ∃ l : List X, l.length ≤ cap d r ∧
      ∀ y k, k ≤ r → Path e x y k → y ∈ l) :
    N ≤ hubs.length * cap d r :=
  packAt many cover size

end Coverage
