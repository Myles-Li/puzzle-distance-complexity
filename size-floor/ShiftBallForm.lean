-- SPDX-License-Identifier: MIT
-- 五阶普通 Loopover 的分段规整。把新移动插入同轴段，保持等效且不增加步数。
import CoverShift

namespace Coverage.Shift
open Rect Rect.P

abbrev B := Rect.Board 5 5

-- false 表示行，true 表示列。正方向与反方向分别只需一格或两格。
private def turn (s : Bool) : Rect.P (Fin 5) :=
  let r := rot (n := 5) (by decide)
  if s then r else r.rev

def one (a : Bool) (i : Fin 5) (s : Bool) : B :=
  if a then C i (turn s) else R i (turn s)

def pack (a : Bool) (i : Fin 5) (s b : Bool) : B :=
  if b then one a i s * one a i s else one a i s

def cost (b : Bool) : Nat := if b then 2 else 1

theorem cost_pos (b : Bool) : 0 < cost b := by
  cases b <;> decide

private theorem directions {v : B} (u : Rect.Unit v) :
    ∃ a i s, v = one a i s := by
  cases u with
  | right i _ => exact ⟨false, i, true, rfl⟩
  | left i _ => exact ⟨false, i, false, rfl⟩
  | down j _ => exact ⟨true, j, true, rfl⟩
  | up j _ => exact ⟨true, j, false, rfl⟩

private theorem opposite (a : Bool) (i : Fin 5) (s : Bool) :
    one a i (!s) = (one a i s).rev := by
  cases a <;> cases s <;> simp [one, turn]

-- 逐格核对长度为五的循环上同向三步等于反向两步。
private theorem third_turn (s : Bool) :
    turn s * (turn s * turn s) = turn (!s) * turn (!s) := by
  apply Rect.P.ext
  cases s <;> decide

private theorem triple (a : Bool) (i : Fin 5) (s : Bool) :
    one a i s * (one a i s * one a i s) = one a i (!s) * one a i (!s) := by
  cases a <;> simp [one, ← R_mul, ← C_mul, third_turn]

private theorem disjoint (a : Bool) {i j : Fin 5} (h : i ≠ j) (s t : Bool) :
    one a i s * one a j t = one a j t * one a i s := by
  apply Rect.P.ext
  rintro ⟨r, c⟩
  cases a
  · by_cases e : r = i
    · subst r
      simp [one, R_app, h]
    · simp [one, R_app, e]
  · by_cases e : c = i
    · subst c
      simp [one, C_app, h]
    · simp [one, C_app, e]

private theorem through (a : Bool) {i j : Fin 5} (h : i ≠ j)
    (s t b : Bool) (p : B) :
    one a i s * (pack a j t b * p) = pack a j t b * (one a i s * p) := by
  have step (q : B) :
      one a i s * (one a j t * q) = one a j t * (one a i s * q) := by
    rw [← assoc, disjoint a h, assoc]
  cases b
  · exact step _
  · simp only [pack, if_true, assoc, step]

-- F a l p k 表示从乘积左端读，若首段的轴为 a，线号必须小于 l。
-- 同一段线号严格下降，每次写出该线的一格或两格；换轴后重新开放所有线号。
inductive F : Bool → Nat → B → Nat → Prop where
  | done {u : Bool} {l : Nat} : F u l 1 0
  | push {u : Bool} {l : Nat} {a : Bool} {i : Fin 5} {p : B} {k : Nat}
      (s b : Bool) (ok : u = a → i.val < l) (tail : F a i.val p k) :
      F u l (pack a i s b * p) (k + cost b)

variable {a : Bool} {l k : Nat} {p : B}

private theorem loosen (h : F a l p k) {r : Nat} (hl : l ≤ r) : F a r p k := by
  cases h with
  | done => exact .done
  | push s b ok t => exact .push s b (fun e => Nat.lt_of_lt_of_le (ok e) hl) t

private theorem root (h : F a l p k) (u : Bool) : F u 5 p k := by
  cases h with
  | done => exact .done
  | @push _ _ _ i _ _ s b _ t => exact .push s b (fun _ => i.isLt) t

-- 同一条线相遇时，异向抵消；同向若已满两步便换为反向两步。
private theorem combine {i : Fin 5} (hi : i.val < l) (h : F a i.val p k)
    (s t b : Bool) :
    ∃ n, F a l (one a i s * (pack a i t b * p)) n ∧ n ≤ k + cost b + 1 := by
  by_cases e : s = t
  · subst t
    cases b
    · exact ⟨_, F.push s true (fun _ => hi) h, Nat.le_refl _⟩
    · change ∃ n, F a l (one a i s * (one a i s * one a i s * p)) n ∧ n ≤ k + 2 + 1
      rw [← assoc, triple]
      exact ⟨_, F.push (!s) true (fun _ => hi) h, Nat.le_succ _⟩
  · have neg : s = !t := by cases s <;> cases t <;> simp_all
    subst s
    cases b
    · simp only [pack, Bool.false_eq_true, if_false, opposite, rev_cancel_assoc]
      exact ⟨k, loosen h (Nat.le_of_lt hi), Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)⟩
    · simp only [pack, if_true, opposite, assoc, rev_cancel_assoc]
      exact ⟨_, F.push t false (fun _ => hi) h, by unfold cost; simp; omega⟩

-- 插到最左端，或穿过一条编号更大的线后继续插入。
private theorem insert (h : F a l p k) (i : Fin 5) (s : Bool) (hi : i.val < l) :
    ∃ n, F a l (one a i s * p) n ∧ n ≤ k + 1 := by
  induction h with
  | done => exact ⟨_, F.push s false (fun _ => hi) F.done, Nat.le_refl _⟩
  | @push u r v j x m t b ok tail ih =>
    by_cases top : u = v → j.val < i.val
    · exact ⟨_, F.push s false (fun _ => hi) (F.push t b top tail), Nat.le_refl _⟩
    have eq : u = v := by
      by_cases same : u = v
      · exact same
      · exact False.elim (top (fun e => False.elim (same e)))
    subst v
    by_cases same : i = j
    · subst j
      exact combine hi tail s t b
    have lt : i.val < j.val := by
      have ne : i.val ≠ j.val := fun e => same (Fin.ext e)
      have bad : ¬ j.val < i.val := fun e => top (fun _ => e)
      exact Nat.lt_of_le_of_ne (Nat.le_of_not_lt bad) ne
    obtain ⟨n, h', small⟩ := ih lt
    rw [through u same]
    exact ⟨_, F.push t b ok h', by omega⟩

theorem normalize (h : Rect.Steps k p) (u : Bool) :
    ∃ n, F u 5 p n ∧ n ≤ k := by
  induction h generalizing u with
  | nil => exact ⟨0, .done, Nat.le_refl _⟩
  | snoc _ unit ih =>
    obtain ⟨a, i, s, rfl⟩ := directions unit
    obtain ⟨n, h, hle⟩ := ih a
    obtain ⟨m, z, hme⟩ := insert h i s i.isLt
    exact ⟨m, root z u, by omega⟩

end Coverage.Shift

#print axioms Coverage.Shift.normalize
