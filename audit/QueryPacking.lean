-- SPDX-License-Identifier: MIT
-- 双二进制阈值归约。有限清单的切点编码、混合进制、单问碰撞数。
-- 只依赖 Lean 4.8.0 的 Init。外部的单值像外串定理及电路编译在正文引用、证明。
import Init

namespace QueryPacking

-- 计数函数保留重复阈值，不要求先把列表排序。
def below (d : Nat) : List Nat → Nat
  | [] => 0
  | k :: ks => (if k < d then 1 else 0) + below d ks

theorem below_le (d : Nat) (ks : List Nat) : below d ks ≤ ks.length := by
  induction ks with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
    simp only [below, List.length_cons]
    split <;> omega

theorem below_mono {d e : Nat} (h : d ≤ e) (ks : List Nat) :
    below d ks ≤ below e ks := by
  induction ks with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
    simp only [below]
    split <;> split <;> omega

theorem below_strict {d k : Nat} {ks : List Nat} (h : d ≤ k) (hk : k ∈ ks) :
    below d ks < below (k+1) ks := by
  induction ks with
  | nil => simp at hk
  | cons x xs ih =>
    simp only [below]
    rcases List.mem_cons.mp hk with he | hi
    · have hm := below_mono (show d ≤ k+1 by omega) xs
      split <;> split <;> omega
    · have hm := ih hi
      split <;> split <;> omega

-- 给出假答案个数，面对同尺寸清单中的任意查询都能还原。
theorem cut_correct (d : Nat) {k : Nat} {ks : List Nat} (hk : k ∈ ks) :
    below d ks < below (k+1) ks ↔ d ≤ k := by
  constructor
  · intro h
    by_cases hdk : d ≤ k
    · exact hdk
    · have hm := below_mono (show k+1 ≤ d by omega) ks
      omega
  · intro h
    exact below_strict h hk

def readRow (ks : List Nat) (digit : Nat) : List Bool :=
  ks.map (fun k => decide (digit < below (k+1) ks))

theorem row_correct (d : Nat) (ks : List Nat) :
    readRow ks (below d ks) = ks.map (fun k => decide (d ≤ k)) := by
  unfold readRow
  suffices aux : ∀ xs : List Nat, (∀ k, k ∈ xs → k ∈ ks) →
      xs.map (fun k => decide (below d ks < below (k+1) ks)) =
        xs.map (fun k => decide (d ≤ k)) from aux ks (fun _ h => h)
  intro xs
  induction xs with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro inc
    have h := cut_correct d (inc x (by simp))
    have he : decide (below d ks < below (x+1) ks) = decide (d ≤ x) := by
      simp [h]
    simp only [List.map, he, ih (fun k hk => inc k (by simp [hk]))]

-- 一条记录含一个进制和一个小于进制的取值。
structure Digit where
  radix : Nat
  value : Nat
  valid : value < radix

def encode : List Digit → Nat
  | [] => 0
  | d :: ds => d.value + d.radix * encode ds

def choices : List Digit → Nat
  | [] => 1
  | d :: ds => d.radix * choices ds

theorem encode_small (ds : List Digit) : encode ds < choices ds := by
  induction ds with
  | nil => exact Nat.zero_lt_one
  | cons d ds ih =>
    have prod := Nat.mul_le_mul_left d.radix (show encode ds + 1 ≤ choices ds from ih)
    rw [Nat.mul_add, Nat.mul_one] at prod
    have hv := d.valid
    simp only [encode, choices]
    omega

theorem decode_step (d : Digit) (ds : List Digit) :
    encode (d::ds) % d.radix = d.value ∧
    encode (d::ds) / d.radix = encode ds := by
  have hv := d.valid
  have hp : 0 < d.radix := by omega
  simp only [encode, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv,
    Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hv, Nat.zero_add, and_self]

-- 进制允许由已经解出的记录决定。状态包含模拟器的全部有限内存。
inductive Trace {σ : Type} (arity : σ → Nat) (step : σ → Nat → σ) :
    σ → List Digit → σ → Prop
  | stop (s : σ) : Trace arity step s [] s
  | more (s : σ) (d : Digit) {rest : List Digit} {t : σ}
      (h : arity s = d.radix)
      (tail : Trace arity step (step s d.value) rest t) :
      Trace arity step s (d :: rest) t

def run {σ : Type} (arity : σ → Nat) (step : σ → Nat → σ) : Nat → σ → Nat → σ
  | 0, s, _ => s
  | k+1, s, z => run arity step k (step s (z % arity s)) (z / arity s)

theorem trace_correct {σ : Type} {arity : σ → Nat} {step : σ → Nat → σ}
    {s t : σ} {ds : List Digit} (h : Trace arity step s ds t) :
    run arity step ds.length s (encode ds) = t := by
  induction h with
  | stop => rfl
  | @more s d rest t he _ ih =>
    obtain ⟨hm,hd⟩ := decode_step d rest
    simp only [List.length_cons, run, he, hm, hd, ih]

-- 终止状态上把读数进制设为 1，转移设为原地停留，可将运行补齐到统一步数。
-- 假设正确记录的进制积为 2^(V-C) * P，式 (1) 直接以整数不等式表述。
theorem active_capacity {σ α : Type} {arity : σ → Nat} {step : σ → Nat → σ}
    {s t : σ} {ds : List Digit} (h : Trace arity step s ds t)
    (out : σ → α) (V hbits w C P : Nat)
    (room : V = w + hbits + 1)
    (cost : choices ds = 2^(V-C) * P)
    (outside : ∀ z, z < 2^w → out (run arity step ds.length s z) ≠ out t) :
    2^V < 2^(hbits+1) * (2^(V-C) * P) := by
  have hp : 2^w < choices ds := by
    by_cases h' : 2^w < choices ds
    · exact h'
    · have small := encode_small ds
      exact False.elim (outside _ (by omega : encode ds < 2^w)
        (congrArg out (trace_correct h)))
  have he := Nat.mul_lt_mul_of_pos_left hp
    (show 0 < 2^(hbits+1) from Nat.pow_pos (by decide))
  rw [cost, ← Nat.pow_add, show hbits+1+w = V by omega] at he
  exact he

structure Row where
  cutoff : Nat
  queries : List Nat
  nonempty : queries.length > 0

def Row.digit (r : Row) : Digit :=
  ⟨r.queries.length + 1, below r.cutoff r.queries, Nat.lt_succ_of_le (below_le _ _)⟩

def truth (rows : List Row) : List (List Bool) :=
  rows.map (fun r => r.queries.map (fun k => decide (r.cutoff ≤ k)))

-- 解码时只给每个尺寸的比较清单和一段整数。没有给出其真阈值。
def unpack : List (List Nat) → Nat → List (List Bool)
  | [], _ => []
  | ks :: rs, z =>
    readRow ks (z % (ks.length + 1)) :: unpack rs (z / (ks.length + 1))

theorem unpack_truth (rows : List Row) :
    unpack (rows.map Row.queries) (encode (rows.map Row.digit)) = truth rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨hm,hd⟩ := decode_step r.digit (rs.map Row.digit)
    change encode (r.digit :: rs.map Row.digit) % (r.queries.length + 1) =
      below r.cutoff r.queries at hm
    change encode (r.digit :: rs.map Row.digit) / (r.queries.length + 1) =
      encode (rs.map Row.digit) at hd
    simp only [List.map, unpack, hm, hd, row_correct, ih]
    rfl

def queryCount : List Row → Nat
  | [] => 0
  | r :: rs => r.queries.length + queryCount rs

-- (r+1)^3 ≤ 2^(2r+1)。证明时避免实数对数。
theorem row_cube (r : Nat) (hr : 1 ≤ r) : (r+1)^3 ≤ 2^(2*r+1) := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases h : r = 0
    · subst r; decide
    · have h0 : 1 ≤ r := by omega
      have h1 := Nat.pow_le_pow_left (show 2*(r+1+1) ≤ 3*(r+1) by omega) 3
      rw [Nat.mul_pow, Nat.mul_pow] at h1
      have h2 := Nat.mul_le_mul_left 27 (ih h0)
      rw [show 2*r.succ+1 = (2*r+1)+2 by omega, Nat.pow_add]
      change 8*(r+1+1)^3 ≤ 27*(r+1)^3 at h1
      change (r+1+1)^3 ≤ 2^(2*r+1)*4
      omega

theorem product_cube (rows : List Row) :
    (choices (rows.map Row.digit))^3 ≤ 2^(2*queryCount rows + rows.length) := by
  induction rows with
  | nil => decide
  | cons r rs ih =>
    simp only [List.map, choices, Nat.mul_pow, queryCount, List.length_cons]
    rw [show 2*(r.queries.length + queryCount rs)+(rs.length+1) =
        (2*r.queries.length+1) + (2*queryCount rs + rs.length) by omega,
        Nat.pow_add]
    exact Nat.mul_le_mul (row_cube _ r.nonempty) ih

-- 外用假设为像外性。给定任何由比较答案产生真值表的确定性后处理，
-- 若 w 位记录都不能给出真表，下式约束出现的不同尺寸数。
theorem one_query {α : Type} (rows : List Row) (post : List (List Bool) → α)
    (V h w : Nat) (bound : queryCount rows ≤ V) (room : V ≤ w + h + 1)
    (outside : ∀ z, z < 2^w → post (unpack (rows.map Row.queries) z) ≠ post (truth rows)) :
    V ≤ rows.length + 3*h + 2 := by
  have hp : 2^w < choices (rows.map Row.digit) := by
    by_cases h' : 2^w < choices (rows.map Row.digit)
    · exact h'
    · have small := encode_small (rows.map Row.digit)
      exact False.elim (outside _ (by omega : encode (rows.map Row.digit) < 2^w)
        (congrArg post (unpack_truth rows)))
  have he : w*3 < 2*queryCount rows + rows.length := by
    by_cases hh : w*3 < 2*queryCount rows + rows.length
    · exact hh
    · have h1 := Nat.pow_le_pow_right (show 2 > 0 by decide)
        (show 2*queryCount rows + rows.length ≤ w*3 by omega)
      rw [Nat.pow_mul] at h1
      have h2 := Nat.le_trans (product_cube rows) h1
      have h3 := Nat.pow_le_pow_left (Nat.le_of_lt hp) 2
      have pos : 0 < choices (rows.map Row.digit) :=
        Nat.lt_of_le_of_lt (Nat.zero_le _) hp
      have h4 := Nat.mul_le_mul_right (2^w) h3
      have h5 := Nat.mul_lt_mul_of_pos_left hp
        (show 0 < choices (rows.map Row.digit)^2 from Nat.pow_pos pos)
      have h6 := Nat.lt_of_le_of_lt h4 h5
      rw [← Nat.pow_succ, ← Nat.pow_succ] at h6
      exact False.elim (Nat.not_le_of_lt h6 h2)
  omega

#print axioms cut_correct
#print axioms trace_correct
#print axioms encode_small
#print axioms active_capacity
#print axioms unpack_truth
#print axioms product_cube
#print axioms one_query

end QueryPacking
