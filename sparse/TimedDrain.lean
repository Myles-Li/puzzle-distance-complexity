-- 分时共享线路。对固定区间上已登记牌的清理时间给出有限精确界。
import sparse.SharedLine
namespace TimedDrain
open SharedLine

abbrev Dest := Nat → Nat
abbrev Pos := Nat → Nat → Nat
def marked (d : Dest) (lo hi b j : Nat) := lo ≤ j ∧ j < hi ∧ b ≤ d j
instance (d : Dest) (lo hi b j : Nat) : Decidable (marked d lo hi b j) := by
  unfold marked; infer_instance

def here (d : Dest) (z : Pos) (lo hi b t x j : Nat) :=
  if marked d lo hi b j ∧ z t j ≤ x then 1 else 0
def count (N : Nat) (d : Dest) (z : Pos) (lo hi b t x : Nat) :=
  total N (here d z lo hi b t x)
def through (d : Dest) (z : Pos) (a b t : Nat) :=
  if z (t+1) t ≤ a ∧ b ≤ d t then 1 else 0
def hits (d : Dest) (z : Pos) (a b s t : Nat) :=
  total t (fun j => through d z a b (s+j))

-- 只有在事件完整覆盖所取区间且当前位置存在目标足够远的标记牌时才有此要求。
def Priority (d : Dest) (z : Pos) (lo hi a b s r : Nat) :=
  ∀ t, s ≤ t → t < s+r → through d z a b t = 1 →
  ∀ x, a ≤ x → x < b → (∃ j, marked d lo hi b j ∧ z t j = x) →
    ∃ q, marked d lo hi b q ∧ z t q = x ∧ x < z (t+1) q

variable {N L lo hi a b s r t x : Nat} {d : Dest} {z : Pos}

theorem small (st : Step N L d z) (hb : b ≤ L) (hx : x < b)
    (ht : hi ≤ t) (ht' : t ≤ N) : count N d z lo hi b t x ≤ b-1 := by
  have p := cut_bound (step_trace st) (b-1) (by omega) t ht'
  refine Nat.le_trans ?_ p
  apply total_mono
  intro j _
  unfold here late marked
  split <;> split <;> omega

theorem keep (st : Step N L d z) (ht : hi ≤ t) (ht' : t < N) :
    count N d z lo hi b (t+1) x ≤ count N d z lo hi b t x := by
  apply total_mono
  intro j _
  unfold here marked
  by_cases h : j < hi
  · have := st.monotone t ht' j (by omega)
    split <;> split <;> omega
  · split <;> split <;> omega

theorem drop_at (st : Step N L d z) (ht : hi ≤ t) (ht' : t < N)
    (active : ∃ q, marked d lo hi b q ∧ z t q = x ∧ x < z (t+1) q) :
    count N d z lo hi b (t+1) x + 1 ≤ count N d z lo hi b t x := by
  obtain ⟨q,mq,old,new⟩ := active
  have core : ∀ j, j < N → here d z lo hi b (t+1) x j + (if j=q then 1 else 0)
       ≤ here d z lo hi b t x j := by
    intro j _
    by_cases e : j=q
    · subst j
      simp [here,mq,old,Nat.not_le_of_gt new]
    rw [if_neg e]
    unfold here marked
    by_cases h : j < hi
    · have := st.monotone t ht' j (by omega)
      split <;> split <;> omega
    · split <;> split <;> omega
  have qn : q < N := by unfold marked at mq;omega
  have p := total_mono N (f := fun j => here d z lo hi b (t+1) x j +
    (if j=q then 1 else 0)) (g := here d z lo hi b t x) core
  rw [total_add,one_cell,if_pos qn] at p
  exact p

theorem empty_at (ha : 1 ≤ x)
    (absent : ¬∃ j, marked d lo hi b j ∧ z t j = x) :
    count N d z lo hi b t x ≤ count N d z lo hi b t (x-1) := by
  apply total_mono
  intro j _
  unfold here
  by_cases m : marked d lo hi b j
  · have ne : z t j ≠ x := fun h => absent ⟨j,m,h⟩
    simp only [m,true_and]
    split <;> split <;> omega
  · simp [m]

theorem no_left (st : Step N L d z) (ht : s+t ≤ N) (hs : hi ≤ s)
    (ha : 1 ≤ a) (initial : ∀ j, marked d lo hi b j → a ≤ z s j) :
    count N d z lo hi b (s+t) (a-1) = 0 := by
  induction t with
  | zero =>
    rw [Nat.add_zero]
    apply Nat.eq_zero_of_le_zero
    refine Nat.le_trans (m := total N (fun _ => 0)) ?_ (by rw [zero_total];omega)
    apply total_mono
    intro j _
    unfold here
    split
    · rename_i q
      have := initial j q.1
      omega
    · omega
  | succ t ih =>
    rw [Nat.add_succ,Nat.succ_eq_add_one (s+t)]
    have k := keep (lo := lo) (x := a-1) (b := b) st
      (show hi ≤ s+t by omega) (by omega)
    have p := ih (by omega)
    omega

theorem estimate (st : Step N L d z) (ha : 1 ≤ a) (hb : b ≤ L)
    (hs : hi ≤ s) (hn : s+r ≤ N)
    (initial : ∀ j, marked d lo hi b j → a ≤ z s j)
    (pr : Priority d z lo hi a b s r) :
    ∀ t, t ≤ r → ∀ x, a ≤ x → x < b →
      count N d z lo hi b (s+t) x ≤ (b-1+(x-a))-hits d z a b s t := by
  intro t
  induction t with
  | zero =>
    intro _ x _ xb
    have k := small (lo := lo) st hb xb hs (show s ≤ N by omega)
    simp only [hits,total,Nat.add_zero,Nat.sub_zero]
    omega
  | succ t ih =>
    intro ht x ax xb
    have k := ih (by omega) x ax xb
    have p := keep (lo := lo) (x := x) (b := b) st
      (show hi ≤ s+t by omega) (by omega)
    have l : hits d z a b s (t+1) = hits d z a b s t + through d z a b (s+t) := rfl
    rw [Nat.add_succ,Nat.succ_eq_add_one (s+t),l]
    by_cases cov : through d z a b (s+t) = 1
    · rw [cov]
      by_cases active : ∃ j, marked d lo hi b j ∧ z (s+t) j = x
      · have q := pr (s+t) (by omega) (by omega) cov x ax xb active
        have := drop_at st (show hi ≤ s+t by omega) (by omega) q
        omega
      · have q := empty_at (N := N) (by omega) active
        by_cases eq : x=a
        · subst x
          have := no_left (t := t) st (by omega) hs ha initial
          omega
        · have := ih (by omega) (x-1) (by omega) (by omega)
          omega
    · have v : through d z a b (s+t) = 0 := by
        unfold through at cov ⊢
        split <;> split at cov <;> omega
      rw [v]
      omega

theorem clear (st : Step N L d z) (ha : 1 ≤ a) (ab : a ≤ b) (hb : b ≤ L)
    (hs : hi ≤ s) (hn : s+r ≤ N)
    (initial : ∀ j, marked d lo hi b j → a ≤ z s j)
    (pr : Priority d z lo hi a b s r)
    (supply : 2*b ≤ hits d z a b s r) :
    ∀ j, marked d lo hi b j → b ≤ z (s+r) j := by
  by_cases h : a=b
  · subst b
    have q := no_left (t := r) st hn hs ha initial
    intro j mj
    by_cases ge : a ≤ z (s+r) j
    · exact ge
    have jn : j < N := by unfold marked at mj;omega
    have p := total_mono N (f := fun i => if i=j then 1 else 0)
      (g := here d z lo hi a (s+r) (a-1)) (fun i _ => by
        by_cases e : i=j
        · subst i; simp [here,mj,show z (s+r) j ≤ a-1 by omega]
        · simp [e])
    rw [one_cell,if_pos jn] at p
    unfold count at q
    omega
  have q := estimate st ha hb hs hn initial pr r (by omega) (b-1) (by omega) (by omega)
  intro j mj
  by_cases ge : b ≤ z (s+r) j
  · exact ge
  have jn : j < N := by unfold marked at mj;omega
  have p := total_mono N (f := fun i => if i=j then 1 else 0)
    (g := here d z lo hi b (s+r) (b-1)) (fun i _ => by
      by_cases e : i=j
      · subst i; simp [here,mj,show z (s+r) j ≤ b-1 by omega]
      · simp [e])
  rw [one_cell,if_pos jn] at p
  unfold count at q
  omega

#print axioms estimate
#print axioms clear
end TimedDrain
