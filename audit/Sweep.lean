/-
SPDX-License-Identifier: MIT
普通 Loopover 的单轮实现。证明对象是逐次行移一格与列移一格组成的词。
既容许向下列移，也容许向上列移。行固定右移。
-/
import Init
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

namespace TorusSweep
abbrev Pos := Nat × Nat

-- 在 n 个位置的轮上，t≤n，j<n 时的右移。
def roll (n j t : Nat) : Nat := if j+t < n then j+t else j+t-n
def time (n j c : Nat) : Nat := if j ≤ c then c-j else n+c-j
def next (n j : Nat) := roll n j 1
def previous (n j : Nat) := if j = 0 then n-1 else j-1

variable {m n j t c : Nat}
theorem roll_zero (hj : j < n) : roll n j 0 = j := by simp [roll,hj]
theorem roll_full (_hj : j < n) : roll n j n = j := by
  unfold roll; split <;> omega
theorem roll_in (hj : j < n) (ht : t ≤ n) : roll n j t < n := by
  unfold roll; split <;> omega
theorem roll_step (hj : j < n) (ht : t < n) :
    next n (roll n j t) = roll n j (t+1) := by
  unfold next roll
  split <;> split <;> split <;> omega
theorem time_in (hj : j < n) (hc : c < n) : time n j c < n := by
  unfold time; split <;> omega
theorem time_slot (hj : j < n) (hc : c < n) (ht : t < n) :
    time n j c = t ↔ roll n j t = c := by
  unfold time roll; split <;> split <;> omega
theorem roll_inj {i : Nat} (hi : i < n) (hj : j < n) (_ht : t < n)
    (e : roll n i t = roll n j t) : i = j := by
  unfold roll at e
  split at e <;> split at e <;> omega

-- 作用范围限定在 [0,n)。范围外的值完全无关。
structure Perm (n : Nat) where
  f : Nat → Nat
  g : Nat → Nat
  fin : ∀ j, j < n → f j < n
  gin : ∀ j, j < n → g j < n
  fg : ∀ j, j < n → f (g j) = j
  gf : ∀ j, j < n → g (f j) = j
def Perm.inv (p : Perm n) : Perm n := ⟨p.g,p.f,p.gin,p.fin,p.gf,p.fg⟩
def atTime (p : Perm n) (c : Nat) := time n (p.g c) c

theorem time_total (p : Perm n) (hc : c < n) : atTime p c < n :=
  time_in (p.gin c hc) hc

-- 当前第 j 槽来到某列，恰在该时刻推此列，当且仅当它是 f(j)。
theorem hit_slot (p : Perm n) (hj : j < n) (ht : t < n) :
    atTime p (roll n j t) = t ↔ roll n j t = p.f j := by
  have h := roll_in hj (Nat.le_of_lt ht)
  rw [atTime,time_slot (p.gin _ h) h ht]
  constructor
  · intro eq
    have e := roll_inj (p.gin _ h) hj ht eq
    exact (p.fg _ h).symm.trans (congrArg p.f e)
  · intro e
    rw [e,p.gf j hj]
    exact e

theorem fire_time (p : Perm n) (hj : j < n) (ht : t < n) :
    atTime p (p.f j) = t ↔ roll n j t = p.f j := by
  rw [atTime,p.gf j hj,time_slot hj (p.fin _ hj) ht]

-- 列每步沿同一指定方向，取 down 或 up。
inductive Direction where
  | down | up
  deriving DecidableEq
def push (m : Nat) : Direction → Nat → Nat
 | .down => next m
 | .up => previous m
def pre (m : Nat) : Direction → Nat → Nat
 | .down => previous m
 | .up => next m

variable {i r : Nat} {s : Direction}
theorem push_in (hm : 2 ≤ m) (hr : r < m) : push m s r < m := by
  cases s
  · exact roll_in hr (by omega)
  · simp only [push,previous]; split <;> omega
theorem pre_in (hm : 2 ≤ m) (hi : i < m) : pre m s i < m := by
  cases s
  · simp only [pre,previous]; split <;> omega
  · exact roll_in hi (by omega)
theorem push_pre (hm : 2 ≤ m) (hi : i < m) : push m s (pre m s i) = i := by
  cases s <;> simp only [push,pre,previous,next,roll] <;> split <;> split <;> first | contradiction | omega
theorem pre_push (hm : 2 ≤ m) (hi : i < m) : pre m s (push m s i) = i := by
  cases s <;> simp only [push,pre,previous,next,roll] <;> split <;> split <;> first | contradiction | omega
theorem push_ne (hm : 2 ≤ m) (hi : i < m) : push m s i ≠ i := by
  cases s <;> simp only [push,previous,next,roll] <;> split <;> omega
theorem pre_ne (hm : 2 ≤ m) (hi : i < m) : pre m s i ≠ i := by
  cases s <;> simp only [pre,previous,next,roll] <;> split <;> omega


-- 生成元逐牌定义，以位置映射的函数复合作为走法的精确语义。
def right (n i : Nat) (z : Pos) : Pos := if z.1=i then (i,next n z.2) else z
def column (m : Nat) (s : Direction) (c : Nat) (z : Pos) : Pos :=
  if z.2=c then (push m s z.1,c) else z

inductive Word (m n : Nat) : Nat → (Pos → Pos) → Prop where
 | empty : Word m n 0 id
 | row {i : Nat} (hi : i < m) : Word m n 1 (right n i)
 | col (s : Direction) {c : Nat} (hc : c < n) : Word m n 1 (column m s c)
 | thenDo {k l : Nat} {f g : Pos → Pos} (a : Word m n k f) (b : Word m n l g) :
     Word m n (k+l) (g ∘ f)

-- 对每个时刻，依次检查前 k 列。某列若时刻正好，就推一格。
def batch (m : Nat) (s : Direction) (p : Perm n) (t : Nat) : Nat → Pos → Pos
 | 0 => id
 | k+1 => if atTime p k = t then column m s k ∘ batch m s p t k else batch m s p t k

def tally : Nat → (Nat → Nat) → Nat
 | 0,_ => 0
 | k+1,f => tally k f + f k

theorem batch_word (m : Nat) (s : Direction) (p : Perm n) (t k : Nat) (hk : k ≤ n) :
    Word m n (tally k (fun c => if atTime p c = t then 1 else 0)) (batch m s p t k) := by
  induction k with
  | zero => exact .empty
  | succ k ih =>
    have w := ih (by omega)
    simp only [tally,batch]
    split
    · exact .thenDo w (.col s (by omega))
    · exact w

theorem batch_eval (m : Nat) (s : Direction) (p : Perm n) (t k r c : Nat) :
    batch m s p t k (r,c) =
    if c<k ∧ atTime p c=t then (push m s r,c) else (r,c) := by
  induction k with
  | zero => simp [batch,Nat.not_lt_zero]
  | succ k ih =>
    by_cases e : c=k
    · subst c
      by_cases b : atTime p k = t <;> simp [batch,b,ih,column]
    · have d : c<k+1 ↔ c<k := by omega
      by_cases b : atTime p k = t
      · simp only [batch, if_pos b,Function.comp_apply,ih,column,d]
        split <;> simp [e]
      · simp [batch,b,ih,d]

theorem tally_add (k : Nat) (f g : Nat → Nat) :
    tally k (fun i => f i + g i) = tally k f + tally k g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [tally,ih]; omega

theorem tally_zero {f : Nat → Nat} (k : Nat) (h : ∀ i, i < k → f i = 0) : tally k f = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [tally,h k (by omega),ih (fun i hi => h i (by omega))]

theorem total_uses (p : Perm n) (k : Nat) (hk : k ≤ n) :
    tally n (fun t => tally k (fun c => if atTime p c = t then 1 else 0)) = k := by
  induction k with
  | zero => exact tally_zero _ (by intros; rfl)
  | succ k ih =>
    simp only [tally,tally_add]
    rw [ih (by omega)]
    have once {j l : Nat} (h : j < l) :
        tally l (fun t => if j=t then 1 else 0)=1 := by
      induction l with
      | zero => omega
      | succ l ih =>
        rw [tally]
        by_cases eq : j=l
        · subst j
          rw [if_pos rfl, tally_zero l (fun i hi => if_neg (by omega))]
        · rw [if_neg eq, ih (by omega)]
    rw [once (time_total p (by omega : k < n))]

def round (m : Nat) (s : Direction) (i : Nat) (p : Perm n) (t : Nat) : Pos → Pos :=
  right n i ∘ batch m s p t n

def sweep (m : Nat) (s : Direction) (i : Nat) (p : Perm n) : Nat → Pos → Pos
 | 0 => id
 | t+1 => round m s i p t ∘ sweep m s i p t

theorem cost (s : Direction) (hi : i < m) (p : Perm n) :
    Word m n (2*n) (sweep m s i p n) := by
  have general (k : Nat) : Word m n
      (tally k (fun t => tally n (fun c => if atTime p c = t then 1 else 0))+k)
      (sweep m s i p k) := by
    induction k with
    | zero => exact .empty
    | succ k ih =>
      have w := Word.thenDo ih
        (Word.thenDo (batch_word m s p k n (Nat.le_refl _)) (Word.row hi))
      simp only [tally,sweep,round]
      rw [show ∀ a b : Nat, a+b+(k+1)=a+k+(b+1) by intros; omega]
      exact w
  have out := general n
  rw [total_uses p n (Nat.le_refl n),← Nat.two_mul] at out
  exact out


theorem round_hit (p : Perm n) (s : Direction) (m i r : Nat)
    (hc : c < n) (e : atTime p c = t) :
    round m s i p t (r,c) = right n i (push m s r,c) := by
  simp [round,batch_eval,hc,e]
theorem round_miss (p : Perm n) (s : Direction) (m i r : Nat)
    (hc : c < n) (e : atTime p c ≠ t) :
    round m s i p t (r,c) = right n i (r,c) := by
  simp [round,batch_eval,hc,e]
theorem right_skip (n c : Nat) (e : r ≠ i) :
    right n i (r,c) = (r,c) := by simp [right,e]
theorem right_self (i c n : Nat) : right n i (i,c) = (i,next n c) := by simp [right]

-- 第一类牌从转动行出发，卸下后终列不再变化。
theorem active (p : Perm n) (s : Direction) (hm : 2 ≤ m) (hi : i < m)
    (hj : j < n) (ht : t ≤ n) :
    sweep m s i p t (i,j) =
    if atTime p (p.f j) < t then (push m s i,p.f j) else (i,roll n j t) := by
  induction t with
  | zero => simp [sweep,roll_zero hj,Nat.not_lt_zero]
  | succ t ih =>
    have htn : t < n := by omega
    rw [sweep,Function.comp_apply,ih (by omega)]
    by_cases h : atTime p (p.f j) < t
    · rw [if_pos h, if_pos (by omega : atTime p (p.f j) < t+1)]
      rw [round_miss p s m i _ (p.fin _ hj) (by omega),right_skip _ _ (push_ne hm hi)]
    rw [if_neg h]
    by_cases e : atTime p (p.f j) = t
    · have slot := (fire_time p hj htn).mp e
      rw [if_pos (by omega : atTime p (p.f j)<t+1),slot,round_hit p s m i _ (p.fin _ hj) e]
      exact right_skip _ _ (push_ne hm hi)
    · have miss : atTime p (roll n j t) ≠ t := fun f =>
        e ((fire_time p hj htn).mpr ((hit_slot p hj htn).mp f))
      rw [if_neg (by omega : ¬atTime p (p.f j)<t+1),
          round_miss p s m i _ (roll_in hj (by omega : t≤n)) miss,
          right_self,roll_step hj htn]

-- 第二类牌从相邻行补入，之后不会再遇到推列。
theorem incoming (p : Perm n) (s : Direction) (hm : 2 ≤ m) (hi : i < m)
    (hc : c < n) (ht : t ≤ n) :
    sweep m s i p t (pre m s i,c) =
    if atTime p c < t then (i,roll n (p.g c) t) else (pre m s i,c) := by
  induction t with
  | zero => simp [sweep,Nat.not_lt_zero]
  | succ t ih =>
    have htn : t < n := by omega
    have hg := p.gin c hc
    have rel : atTime p c = t ↔ roll n (p.g c) t = c := time_slot hg hc htn
    rw [sweep,Function.comp_apply,ih (by omega)]
    by_cases h : atTime p c < t
    · have miss : atTime p (roll n (p.g c) t) ≠ t := by
        intro f
        have e := (hit_slot p hg htn).mp f
        rw [p.fg c hc] at e
        have := rel.mpr e
        omega
      rw [if_pos h, if_pos (by omega : atTime p c < t+1),
          round_miss p s m i _ (roll_in hg (by omega : t≤n)) miss,
          right_self,roll_step hg htn]
    rw [if_neg h]
    by_cases e : atTime p c = t
    · rw [if_pos (by omega : atTime p c < t+1),round_hit p s m i _ hc e,
          push_pre hm hi,right_self,←roll_step hg htn,rel.mp e]
    · rw [if_neg (by omega : ¬atTime p c < t+1),round_miss p s m i _ hc e]
      exact right_skip _ _ (pre_ne hm hi)

-- 其他牌只在本列被推时移动一次。
theorem stationary (p : Perm n) (s : Direction) (hm : 2 ≤ m) (hr : r < m)
    (hri : r ≠ i) (hrp : r ≠ pre m s i) (hc : c < n) (ht : t ≤ n) :
    sweep m s i p t (r,c) =
    if atTime p c < t then (push m s r,c) else (r,c) := by
  have miss : push m s r ≠ i := by
    intro e
    subst i
    exact hrp (pre_push hm hr).symm
  induction t with
  | zero => simp [sweep,Nat.not_lt_zero]
  | succ t ih =>
    rw [sweep,Function.comp_apply,ih (by omega)]
    by_cases h : atTime p c < t
    · rw [if_pos h, if_pos (by omega : atTime p c < t+1),round_miss p s m i _ hc (by omega)]
      exact right_skip _ _ miss
    rw [if_neg h]
    by_cases e : atTime p c = t
    · rw [if_pos (by omega : atTime p c < t+1),round_hit p s m i _ hc e]
      exact right_skip _ _ miss
    · rw [if_neg (by omega : ¬atTime p c < t+1),round_miss p s m i _ hc e]
      exact right_skip _ _ hri


def pairCol (m : Nat) (s : Direction) (i : Nat) (p : Perm n) (r c : Nat) :=
  if r=i then p.f c else if r=pre m s i then p.g c else c

theorem sweep_effect (p : Perm n) (s : Direction) (hm : 2 ≤ m) (hi : i < m)
    (hr : r < m) (hc : c < n) :
    sweep m s i p n (r,c) = (push m s r,pairCol m s i p r c) := by
  by_cases e : r=i
  · subst r
    rw [active p s hm hi hc (Nat.le_refl _),if_pos (time_total p (p.fin c hc))]
    simp [pairCol]
  by_cases f : r=pre m s i
  · subst r
    rw [incoming p s hm hi hc (Nat.le_refl _),if_pos (time_total p hc),
        roll_full (p.gin c hc),push_pre hm hi]
    simp [pairCol,e]
  rw [stationary p s hm hr e f hc (Nat.le_refl _), if_pos (time_total p hc)]
  simp [pairCol,e,f]

-- 核心出口。无论平移符号为何，逻辑第 i 行都作 p，上邻行作 p 的逆。
theorem pair_sweep (p : Perm n) (s : Direction) (hm : 2 ≤ m) (hi : i < m) :
    ∃ F : Pos → Pos, Word m n (2*n) F ∧
      ∀ r c, r<m → c<n → F (r,c) =
        (push m s r,if r=i then p.f c else if r=previous m i then p.g c else c) := by
  cases s with
  | down =>
    refine ⟨_,cost .down hi p,?_⟩
    intro r c hr hc
    exact sweep_effect p .down hm hi hr hc
  | up =>
    have hprev : previous m i < m := pre_in (s := .down) hm hi
    have hnext : next m (previous m i) = i := push_pre (s := .down) hm hi
    have hn : previous m i ≠ i := pre_ne (s := .down) hm hi
    refine ⟨_,cost .up hprev p.inv,?_⟩
    intro r c hr hc
    rw [sweep_effect p.inv .up hm hprev hr hc]
    simp only [pairCol,pre,Perm.inv,hnext]
    by_cases e : r=i
    · subst r
      simp [Ne.symm hn]
    · simp [e]

-- 辅助代数。两个共轭对合的积在一行实现，同时保证上邻行的逆序乘积为恒等。
theorem correction {X : Type} (a b binv v : X → X)
    (ha : ∀ x, a (a x) = x) (hb : ∀ x, b (binv x) = x) (hb' : ∀ x, binv (b x) = x)
    (hconj : ∀ x, a (b x) = b (v x)) :
    let c := binv ∘ a
    let cinv := a ∘ b
    (∀ x, c (cinv x) = x) ∧ (∀ x, cinv (c x) = x) ∧
    (∀ x, c (b (a x)) = v (a x)) ∧ (∀ x, cinv (binv (a x)) = x) := by
  dsimp only [Function.comp_apply]
  exact ⟨fun x => by rw [ha,hb'],fun x => by rw [hb,ha],
         fun x => by rw [hconj,hb'],fun x => by rw [hb,ha]⟩

theorem total_length {m n e : Nat} (h : e ≤ 9) :
    2*(m+2)*(2*n)+(n+2)*(2*m)+e ≤ 6*m*n+8*n+4*m+9 := by
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm n m,
             Nat.mul_left_comm m 2,Nat.mul_left_comm n 2]
  omega

end TorusSweep
#print axioms TorusSweep.pair_sweep
#print axioms TorusSweep.correction
#print axioms TorusSweep.total_length

