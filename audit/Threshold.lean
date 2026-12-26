-- SPDX-License-Identifier: MIT
-- 同一尺寸和极性的阈值查询形成一条链。核验按二进制分桶、选择、
-- 多层自归约和总宽度上界。仅依赖 Lean 4.8 的 Init。
import Init
namespace Threshold

variable {X : Type}

def SomeP (p : X → Prop) (xs : List X) : Prop := ∃ x, x ∈ xs ∧ p x

@[simp] theorem some_cons {p : X → Prop} {x : X} {xs : List X} :
    SomeP p (x :: xs) ↔ p x ∨ SomeP p xs := by
  constructor
  · rintro ⟨y, hy, yp⟩
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact .inl yp
    · exact .inr ⟨y,hy',yp⟩
  · rintro (h | ⟨y, hy, yp⟩)
    · exact ⟨x, List.mem_cons.mpr (.inl rfl), h⟩
    · exact ⟨y, List.mem_cons.mpr (.inr hy), yp⟩

@[simp] theorem some_nil {p : X → Prop} : ¬ SomeP p [] := by
  rintro ⟨_, h, _⟩
  cases h

theorem some_cat {p : X → Prop} {xs ys : List X} :
    SomeP p (xs ++ ys) ↔ SomeP p xs ∨ SomeP p ys := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, or_assoc]

theorem all_cat {p : X → Prop} {xs ys : List X} :
    (∀ z ∈ xs ++ ys, p z) ↔ (∀ z ∈ xs, p z) ∧ (∀ z ∈ ys, p z) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, and_assoc]

-- key 是尺寸和极性的联合编号。分数越大越易让该查询成立。
structure Row (X : Type) where
  owner : X
  key : Nat
  score : Nat

abbrev Accept := Nat → Nat → Prop
def Hit (A : Accept) (x : Row X) := A x.key x.score
def Mono (A : Accept) := ∀ k i j, i ≤ j → A k i → A k j

-- 同桶中只保留一行，即最有利的一行。
def winner (x : Row X) : List (Row X) → Row X
  | [] => x
  | y :: ys => winner (if x.score ≤ y.score then y else x) ys

theorem winner_mem (x : Row X) (xs : List (Row X)) :
    winner x xs ∈ x :: xs := by
  induction xs generalizing x with
  | nil => simp [winner]
  | cons y ys ih =>
    rw [winner]
    split
    · exact List.mem_cons.mpr (.inr (ih y))
    · simp only [List.mem_cons] at *
      exact (ih x).imp_right Or.inr

theorem winner_hit (A : Accept) (hA : Mono A) (x : Row X)
    (xs : List (Row X)) (k : Nat) (h : ∀ z ∈ x :: xs, z.key = k) :
    Hit A (winner x xs) ↔ SomeP (Hit A) (x :: xs) := by
  induction xs generalizing x with
  | nil => simp [winner]
  | cons y ys ih =>
    simp only [List.forall_mem_cons] at h
    obtain ⟨hx,hy,hs⟩ := h
    rw [winner]
    split
    next hxy =>
      rw [ih y (List.forall_mem_cons.mpr ⟨hy,hs⟩)]
      simp only [some_cons, Hit, hx, hy]
      exact ⟨Or.inr, fun v => v.elim (fun t => .inl (hA k _ _ hxy t)) id⟩
    next hxy =>
      rw [ih x (List.forall_mem_cons.mpr ⟨hx,hs⟩)]
      simp only [some_cons, Hit, hx, hy]
      constructor
      · exact fun v => v.imp_right Or.inr
      · rintro (v | v | v)
        · exact .inl v
        · exact .inl (hA k _ _ (by omega) v)
        · exact .inr v

-- 实际分桶只递归非空输入。每层每行受检两次，无须遍历全部可能尺寸。
def bucket (d lo : Nat) (xs : List (Row X)) : List X :=
  match xs with
  | [] => []
  | x :: ys =>
    match d with
    | 0 => [(winner x ys).owner]
    | t+1 =>
      let m := lo + 2^t
      bucket t lo ((x :: ys).filter (fun z => decide (z.key < m))) ++
        bucket t m ((x :: ys).filter (fun z => decide (m ≤ z.key)))
termination_by d

theorem bucket_size (d lo : Nat) (xs : List (Row X)) :
    (bucket d lo xs).length ≤ 2^d := by
  induction d generalizing lo xs with
  | zero => cases xs <;> simp [bucket]
  | succ d ih =>
    cases xs with
    | nil => simp [bucket]
    | cons x ys =>
      rw [bucket, List.length_append, Nat.pow_succ, Nat.mul_two]
      exact Nat.add_le_add (ih _ _) (ih _ _)


-- 分桶后的所有来源都来自输入，且输入中只要有真查询，输出中就有好来源。
theorem bucket_good (d lo : Nat) (xs : List (Row X))
    (A : Accept) (hA : Mono A) (good valid : X → Prop)
    (h : ∀ z ∈ xs, lo ≤ z.key ∧ z.key < lo + 2^d ∧
      valid z.owner ∧ (Hit A z → good z.owner)) :
    (∀ x ∈ bucket d lo xs, valid x) ∧
    (SomeP (Hit A) xs → SomeP good (bucket d lo xs)) := by
  induction d generalizing lo xs with
  | zero =>
    cases xs with
    | nil => simp [bucket]
    | cons x ys =>
      rw [bucket]
      have hwin := h _ (winner_mem x ys)
      have hkey : ∀ z ∈ x :: ys, z.key = lo := by
        intro z hz
        have t := h z hz
        simp only [Nat.pow_zero] at t
        omega
      refine ⟨?_, ?_⟩
      · simp only [List.forall_mem_cons]
        exact ⟨hwin.2.2.1, by simp⟩
      · intro hh
        exact some_cons.mpr (.inl (hwin.2.2.2 ((winner_hit A hA x ys lo hkey).mpr hh)))
  | succ d ih =>
    cases xs with
    | nil => simp [bucket]
    | cons x ys =>
      let m := lo + 2^d
      let left := (x :: ys).filter (fun z => decide (z.key < m))
      let right := (x :: ys).filter (fun z => decide (m ≤ z.key))
      have hl : ∀ z ∈ left, lo ≤ z.key ∧ z.key < lo + 2^d ∧
          valid z.owner ∧ (Hit A z → good z.owner) := by
        intro z hz
        obtain ⟨hmem, hb⟩ := List.mem_filter.mp hz
        exact ⟨(h z hmem).1, of_decide_eq_true hb, (h z hmem).2.2⟩
      have hr : ∀ z ∈ right, m ≤ z.key ∧ z.key < m + 2^d ∧
          valid z.owner ∧ (Hit A z → good z.owner) := by
        intro z hz
        obtain ⟨hmem, hb⟩ := List.mem_filter.mp hz
        have htop := (h z hmem).2.1
        rw [Nat.pow_succ, Nat.mul_two, ← Nat.add_assoc] at htop
        exact ⟨of_decide_eq_true hb, htop, (h z hmem).2.2⟩
      obtain ⟨vl,gl⟩ := ih lo left hl
      obtain ⟨vr,gr⟩ := ih m right hr
      rw [bucket, all_cat, some_cat]
      refine ⟨⟨vl,vr⟩, ?_⟩
      rintro ⟨z,hz,hzh⟩
      by_cases ht : z.key < m
      · exact .inl (gl ⟨z, List.mem_filter.mpr ⟨hz,decide_eq_true ht⟩, hzh⟩)
      · exact .inr (gr ⟨z, List.mem_filter.mpr
          ⟨hz,decide_eq_true (show m ≤ z.key by omega)⟩, hzh⟩)

def queries (q : X → List (Nat × Nat)) : List X → List (Row X)
  | [] => []
  | x :: xs =>
    (q x).map (fun p => Row.mk x p.1 p.2) ++ queries q xs

theorem query_mem (q : X → List (Nat × Nat)) (xs : List X) (z : Row X) :
    z ∈ queries q xs ↔ z.owner ∈ xs ∧ (z.key,z.score) ∈ q z.owner := by
  induction xs with
  | nil => simp [queries]
  | cons x xs ih =>
    rw [queries]
    have cat (as bs : List (Row X)) :
        z ∈ as ++ bs ↔ z ∈ as ∨ z ∈ bs := by
      induction as with
      | nil => simp
      | cons a as h => simp [h, or_assoc]
    rw [cat, List.mem_map, ih, List.mem_cons]
    cases z with
    | mk w k v =>
      simp only [Row.mk.injEq]
      constructor
      · rintro (⟨⟨a,b⟩,hm,rfl,rfl,rfl⟩ | ⟨hw,hm⟩)
        · exact ⟨.inl rfl,hm⟩
        · exact ⟨.inr hw,hm⟩
      · rintro ⟨hw,hm⟩
        rcases hw with rfl | hw'
        · exact .inl ⟨(k,v),hm,rfl,rfl,rfl⟩
        · exact .inr ⟨hw', hm⟩

-- 每行还可是不被当前实际阈值满足的查询，故反向用“来源仍合法”推回。
def prune (d : Nat) (q : X → List (Nat × Nat)) (xs : List X) :=
  let ys := bucket d 0 (queries q xs)
  if xs.length ≤ ys.length then xs else ys

theorem prune_ok (d : Nat) (q : X → List (Nat × Nat)) (xs : List X)
    (A : Accept) (hA : Mono A) (good valid : X → Prop)
    (hx : ∀ x ∈ xs, valid x)
    (hbound : ∀ x, valid x → ∀ r ∈ q x, r.1 < 2^d)
    (hor : ∀ x, valid x → (good x ↔ SomeP (fun r => A r.1 r.2) (q x))) :
    (prune d q xs).length ≤ xs.length ∧ (prune d q xs).length ≤ 2^d ∧
    (∀ x ∈ prune d q xs, valid x) ∧ (SomeP good xs ↔ SomeP good (prune d q xs)) := by
  have hb := bucket_size d 0 (queries q xs)
  have spec := bucket_good d 0 (queries q xs) A hA good (fun x => x ∈ xs) (by
    intro z hz
    obtain ⟨hmem,hq⟩ := (query_mem q xs z).mp hz
    refine ⟨Nat.zero_le _, ?_, hmem, ?_⟩
    · rw [Nat.zero_add]
      exact hbound _ (hx _ hmem) _ hq
    · intro hh
      exact (hor _ (hx _ hmem)).mpr ⟨(z.key,z.score),hq,hh⟩)
  unfold prune
  dsimp only
  split
  · exact ⟨Nat.le_refl _, by omega, hx, Iff.rfl⟩
  · refine ⟨by omega, hb, fun x hm => hx x (spec.1 x hm), ?_, ?_⟩
    · rintro ⟨x,hmem,hg⟩
      obtain ⟨⟨k,s⟩,hq,hh⟩ := (hor x (hx x hmem)).mp hg
      exact spec.2 ⟨⟨x,k,s⟩, (query_mem q xs _).mpr ⟨hmem,hq⟩, hh⟩
    · rintro ⟨x,hmem,hg⟩
      exact ⟨x,spec.1 x hmem,hg⟩


-- 每层对保留的子问题同时作二分，自归约关系由问题本身提供。
def expand (f g : X → X) : List X → List X
  | [] => []
  | x :: xs => f x :: g x :: expand f g xs

theorem expand_ok (f g : X → X) (xs : List X)
    (good p r : X → Prop) (hx : ∀ x ∈ xs, p x)
    (hs : ∀ x, p x → r (f x) ∧ r (g x) ∧ (good x ↔ good (f x) ∨ good (g x))) :
    (expand f g xs).length = xs.length * 2 ∧
    (∀ x ∈ expand f g xs, r x) ∧ (SomeP good xs ↔ SomeP good (expand f g xs)) := by
  induction xs with
  | nil => simp [expand]
  | cons x xs ih =>
    obtain ⟨hp,hps⟩ := List.forall_mem_cons.mp hx
    obtain ⟨hf,hg,hh⟩ := hs x hp
    obtain ⟨hw,hr,he⟩ := ih hps
    simp only [expand, List.length_cons, List.forall_mem_cons, some_cons, hw]
    exact ⟨by omega, ⟨hf,hg,hr⟩, by rw [hh, he, or_assoc]⟩

-- start 是初始公式。d j 是第 j 层标识查询分组所需的比特上界。
def frontier (start : X) (f g : Nat → X → X) (d : Nat → Nat)
    (q : Nat → X → List (Nat × Nat)) : Nat → List X
  | 0 => [start]
  | j+1 => prune (d (j+1)) (q (j+1)) (expand (f j) (g j) (frontier start f g d q j))

-- 从第 0 层到给定深度的所有保留层同时满足结论。第 0 层不必调用归约。
theorem frontier_ok (start : X) (f g : Nat → X → X) (d : Nat → Nat)
    (q : Nat → X → List (Nat × Nat)) (A : Accept) (hA : Mono A)
    (good : X → Prop) (valid : Nat → X → Prop)
    (v : Nat) (h0 : valid 0 start)
    (hs : ∀ j, j < v → ∀ x, valid j x →
      valid (j+1) (f j x) ∧ valid (j+1) (g j x) ∧
      (good x ↔ good (f j x) ∨ good (g j x)))
    (hbound : ∀ j, j ≤ v → ∀ x, valid j x → ∀ r ∈ q j x, r.1 < 2^(d j))
    (hor : ∀ j, j ≤ v → ∀ x, valid j x →
      (good x ↔ SomeP (fun r => A r.1 r.2) (q j x)))
    (j : Nat) (hj : j ≤ v) :
    (frontier start f g d q j).length ≤ 2^j ∧
    (frontier start f g d q j).length ≤ 2^(d j) ∧
    (∀ x ∈ frontier start f g d q j, valid j x) ∧
    (good start ↔ SomeP good (frontier start f g d q j)) := by
  induction j with
  | zero =>
    have hp : 1 ≤ 2^(d 0) := by exact Nat.pow_pos (a := 2) (n := d 0) (by decide)
    simp [frontier, hp, h0]
  | succ j ih =>
    obtain ⟨hw,_,hp,he⟩ := ih (by omega)
    obtain ⟨hlen,hr,hg⟩ := expand_ok (f j) (g j) _ good _ _ hp (hs j hj)
    obtain ⟨hl,hu,hv,ha⟩ := prune_ok (d (j+1)) (q (j+1)) _ A hA good _ hr
      (hbound _ hj) (hor _ hj)
    rw [frontier, Nat.pow_succ]
    rw [hlen] at hl
    exact ⟨by omega, hu, hv, he.trans (hg.trans ha)⟩

-- 总宽度的精确整数估计。j 已赋值，u 未赋值。q*d ≤ a*u+b 是分组位数约束。
theorem balance {w d j u a b q : Nat} (hq : 0 < q) (h : q*d ≤ a*u + b)
    (hj : w ≤ 2^j) (hd : w ≤ 2^d) :
    w ≤ 2^((a*(j+u)+b)/(a+q)) := by
  have hm : w ≤ 2^(min j d) := by
    cases Nat.le_total j d with
    | inl ha => rwa [Nat.min_eq_left ha]
    | inr ha => rwa [Nat.min_eq_right ha]
  have hleft := Nat.mul_le_mul_left a (Nat.min_le_left j d)
  have hright := Nat.mul_le_mul_left q (Nat.min_le_right j d)
  apply Nat.le_trans hm
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.le_div_iff_mul_le (by omega : 0 < a+q)).mpr
  rw [Nat.mul_comm, Nat.add_mul, Nat.mul_add]
  omega

-- 双二进制输入的下界门槛。删掉显然极小的 k 后 n^a ≤ 2^z*k。
theorem active_key {n k a z ln lk d : Nat}
    (hn : n < 2^ln) (hk : k < 2^lk) (h : n^a ≤ 2^z*k)
    (hd : ln+lk+z ≤ (a+1)*d) :
    n < 2^d := by
  have hk' : n^a < 2^(z+lk) := by
    rw [Nat.pow_add]
    exact Nat.lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_left hk (Nat.pow_pos (by decide)))
  have hpow : n^(a+1) < 2^(z+lk+ln) := by
    rw [Nat.pow_succ, Nat.pow_add]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt hk'))
      (Nat.mul_lt_mul_of_pos_left hn (Nat.pow_pos (by decide)))
  have hb := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show z+lk+ln ≤ d*(a+1) by rw [Nat.mul_comm]; omega)
  rw [Nat.pow_mul] at hb
  apply Nat.lt_of_not_ge
  intro hf
  exact Nat.not_le_of_lt hpow (Nat.le_trans hb (Nat.pow_le_pow_left hf _))

-- 双极性可以用最低位区分，另加常数真和假时预留键 0 和 1。
theorem signed_key {n d : Nat} (h : n < 2^d) :
    2*n+1 < 2^(d+1) := by
  rw [Nat.pow_succ]
  omega



-- 同长度的一元尺寸、二进制阈值，只有常数多个尺寸落在非平凡区间。
-- 阈值均按正数编码，l₁+1、l₂+1 为标准二进制字长。
theorem advice_window {n₁ n₂ l₁ l₂ k₁ k₂ a s t : Nat} (hn : n₁ ≤ n₂)
    (hl : n₁ + l₁ = n₂ + l₂) (h₁ : 2^l₁ ≤ k₁) (h₂ : k₂ < 2^(l₂+1))
    (hu : k₁ < 2^t*n₁^a) (hd : n₂^a ≤ 2^s*k₂) :
    n₂ ≤ n₁+s+t := by
  have hpow : 2^l₁ < 2^(t+(s+(l₂+1))) := by
    rw [Nat.pow_add, Nat.pow_add]
    have hi := Nat.lt_of_le_of_lt hd (Nat.mul_lt_mul_of_pos_left h₂
      (Nat.pow_pos (by decide)))
    have he := Nat.lt_of_le_of_lt (Nat.pow_le_pow_left hn a) hi
    exact Nat.lt_trans (Nat.lt_of_le_of_lt h₁ hu) (Nat.mul_lt_mul_of_pos_left he
      (Nat.pow_pos (by decide)))
  have hh : ¬ t+(s+(l₂+1)) ≤ l₁ := by
    intro h
    exact Nat.not_le_of_lt hpow (Nat.pow_le_pow_right (by decide) h)
  omega

-- 逃离穷举所需的位数条件。剩余变量少于 r 时，若 d 始终 ≤ v−r，
-- 提前的层也由二叉分支数给出同一上界。
theorem savings {j u v r d w : Nat} (hv : j+u=v) (hr : r ≤ v)
    (hd : u < r → d ≤ v-r) (hj : w ≤ 2^j) (hb : w ≤ 2^d) :
    w ≤ 2^(v-r) := by
  by_cases h : u < r
  · exact Nat.le_trans hb (Nat.pow_le_pow_right (by decide) (hd h))
  · exact Nat.le_trans hj (Nat.pow_le_pow_right (by decide) (by omega))

-- 将抽象树落实到对长度恰为 v 的布尔串找见证。test 可取原电路的求值函数。
-- 算法只看 q 给出的键和分数，在叶子调用 test，完全不接受真值表 A 作参数。
abbrev Bits := List Bool
def feasible (v : Nat) (test : Bits → Bool) (x : Bits) :=
  ∃ y : Bits, x.length + y.length = v ∧ test (x ++ y) = true

def child (b : Bool) (_ : Nat) (x : Bits) := x ++ [b]

theorem split_feasible (v j : Nat) (test : Bits → Bool)
    (x : Bits) (hj : j < v) (hx : x.length = j) :
    feasible v test x ↔ feasible v test (child false j x) ∨ feasible v test (child true j x) := by
  constructor
  · rintro ⟨y,hy,h⟩
    cases y with
    | nil => simp only [List.length_nil] at hy; omega
    | cons b y =>
      have hh : feasible v test (child b j x) := by
        refine ⟨y, ?_, ?_⟩
        · simp only [child, List.length_append, List.length_cons, List.length_nil] at *
          omega
        · simpa [child, List.append_assoc] using h
      cases b
      · exact .inl hh
      · exact .inr hh
  · have back (b : Bool) : feasible v test (child b j x) → feasible v test x := by
      rintro ⟨y,hy,h⟩
      refine ⟨b :: y, ?_, ?_⟩
      · simp only [child, List.length_append, List.length_cons, List.length_nil] at *
        omega
      · simpa [child, List.append_assoc] using h
    exact fun h => h.elim (back false) (back true)

def solve (v : Nat) (test : Bits → Bool) (d : Nat → Nat)
    (q : Nat → Bits → List (Nat × Nat)) : Bool :=
  (frontier [] (child false) (child true) d q v).any test

theorem witness_decision (v : Nat) (test : Bits → Bool) (d : Nat → Nat)
    (q : Nat → Bits → List (Nat × Nat)) (A : Accept) (hA : Mono A)
    (hbound : ∀ j, j ≤ v → ∀ x : Bits, x.length = j → ∀ r ∈ q j x, r.1 < 2^(d j))
    (hor : ∀ j, j ≤ v → ∀ x : Bits, x.length = j →
      (feasible v test x ↔ SomeP (fun r => A r.1 r.2) (q j x))) :
    ((solve v test d q = true) ↔ ∃ w : Bits, w.length = v ∧ test w = true) ∧
    (∀ j, j ≤ v → (frontier [] (child false) (child true) d q j).length ≤ 2^j ∧
        (frontier [] (child false) (child true) d q j).length ≤ 2^(d j)) := by
  have tree := frontier_ok [] (child false) (child true) d q A hA
    (feasible v test) (fun j x => x.length = j) v rfl (by
      intro j hj x hx
      exact ⟨by simp [child, hx], by simp [child, hx], split_feasible v j test x hj hx⟩)
    hbound hor
  constructor
  · obtain ⟨_,_,hvalid,hgood⟩ := tree v (Nat.le_refl _)
    rw [solve, List.any_eq_true]
    constructor
    · rintro ⟨x,hx,hm⟩
      exact ⟨x,hvalid x hx,hm⟩
    · rintro ⟨w,hw,htrue⟩
      have hroot : feasible v test [] := ⟨w,by simpa using hw,by simpa using htrue⟩
      obtain ⟨x,hx,y,hy,h⟩ := hgood.mp hroot
      have he := hvalid x hx
      have hnil := List.length_eq_zero.mp (show y.length = 0 by omega)
      exact ⟨x,hx,by simpa [hnil] using h⟩
  · intro j hj
    exact ⟨(tree j hj).1,(tree j hj).2.1⟩

-- 为每条剩余的活跃查询分配足够的键位，外加一位极性。
-- alpha 是每个未赋值变量的查询位预算，b 是统一加性开销。
def keyBits (v alpha b s a j : Nat) :=
  (alpha*(v-j) + b + s + a) / (a+1) + 1

-- 输入前提只给出每行查询的编码与下界关系，不另假设同层宽度上界。
theorem balanced_decision (v alpha b s a : Nat) (test : Bits → Bool)
    (q : Nat → Bits → List (Nat × Nat)) (A : Accept) (hA : Mono A)
    (hqueries : ∀ j, j ≤ v → ∀ x : Bits, x.length = j → ∀ r ∈ q j x,
      r.1 ≤ 1 ∨ ∃ n k ln lk : Nat, r.1 ≤ 2*n+1 ∧
        n < 2^ln ∧ k < 2^lk ∧ n^a ≤ 2^s*k ∧ ln+lk ≤ alpha*(v-j)+b)
    (hor : ∀ j, j ≤ v → ∀ x : Bits, x.length = j →
      (feasible v test x ↔ SomeP (fun r => A r.1 r.2) (q j x))) :
    ((solve v test (keyBits v alpha b s a) q = true) ↔
      ∃ w : Bits, w.length = v ∧ test w = true) ∧
    (∀ j, j ≤ v →
      (frontier [] (child false) (child true) (keyBits v alpha b s a) q j).length ≤
      2^((alpha*v + (b+s+2*a+1))/(alpha+(a+1)))) := by
  have hp : 0 < a+1 := by omega
  obtain ⟨hc,hw⟩ := witness_decision v test (keyBits v alpha b s a) q A hA (by
    intro j hj x hx r hr
    let m := alpha*(v-j) + b + s + a
    have hm := Nat.mod_add_div m (a+1)
    have hlt := Nat.mod_lt m hp
    rcases hqueries j hj x hx r hr with hc | ⟨n,k,ln,lk,hrk,hn,hk,ha,hl⟩
    · apply Nat.lt_of_le_of_lt hc
      exact Nat.pow_lt_pow_of_lt (a := 2) (n := 0)
        (by decide) (by unfold keyBits; exact Nat.succ_pos _)
    · have hd : ln+lk+s ≤ (a+1)*(m/(a+1)) := by omega
      exact Nat.lt_of_le_of_lt hrk (signed_key (active_key hn hk ha hd))) hor
  refine ⟨hc, ?_⟩
  intro j hj
  obtain ⟨h1,h2⟩ := hw j hj
  have hn : (a+1)*keyBits v alpha b s a j ≤ alpha*(v-j)+(b+s+2*a+1) := by
    unfold keyBits
    rw [Nat.mul_succ]
    have he := Nat.mul_div_le (alpha*(v-j)+b+s+a) (a+1)
    omega
  have h := balance hp hn h1 h2
  rw [Nat.add_sub_of_le hj] at h
  exact h

#print axioms bucket_good
#print axioms prune_ok
#print axioms frontier_ok
#print axioms balance
#print axioms active_key
#print axioms signed_key
#print axioms advice_window
#print axioms savings
#print axioms witness_decision
#print axioms balanced_decision
end Threshold
