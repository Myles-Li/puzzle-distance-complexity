-- SPDX-License-Identifier: MIT
import Init

/-! 三倍槽位中的逐行选择。列号互异，列号减去行号也互异。 -/
namespace Loom

structure Pick (r : Nat) where
  f : Nat → Nat
  room : ∀ i, i<r → f i<3*r
  left : ∀ i j, i<r → j<r → f i=f j → i=j
  right : ∀ i j, i<r → j<r → i+f j=j+f i → i=j


/- 每挖掉一个禁用位置，就把其右侧的序号顺移一格。
   重复禁用同一个槽位也可以，只会多跳过一格。 -/
def liftPast (k y : Nat) := if y < k then y else y+1
def pull (k x : Nat) := if x < k then x else x-1

theorem recover (k y : Nat) : pull k (liftPast k y)=y := by
  unfold pull liftPast
  split <;> first | rfl | split <;> omega

theorem jump (k y : Nat) : liftPast k y≠k := by
  unfold liftPast
  split <;> omega

theorem small (k y : Nat) : liftPast k y ≤ y+1 := by
  unfold liftPast
  split <;> omega

def vacancy : Nat → (Nat → Nat) → Nat → Nat
  | 0, _, y => y
  | m+1, bad, y => liftPast (bad m) (vacancy m (fun i => pull (bad m) (bad i)) y)

theorem vacancy_inj (m : Nat) (bad : Nat → Nat) {x y : Nat}
    (e : vacancy m bad x = vacancy m bad y) : x=y := by
  induction m generalizing bad with
  | zero => exact e
  | succ m ih =>
    have eq := congrArg (pull (bad m)) e
    simp only [vacancy,recover] at eq
    exact ih _ eq

theorem vacancy_le (m : Nat) (bad : Nat → Nat) (x : Nat) :
    vacancy m bad x ≤ x+m := by
  induction m generalizing bad with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    rw [vacancy]
    exact Nat.le_trans (small _ _) (Nat.succ_le_succ (ih _))

theorem vacancy_free (m : Nat) (bad : Nat → Nat) (x i : Nat) (hi : i<m) :
    vacancy m bad x ≠ bad i := by
  induction m generalizing bad with
  | zero => omega
  | succ m ih =>
    rw [vacancy]
    by_cases h : i=m
    · subst i
      exact jump _ _
    intro e
    have eq := congrArg (pull (bad m)) e
    rw [recover] at eq
    exact ih (fun j => pull (bad m) (bad j)) (by omega) eq

def holes (f : Nat → Nat) (m i : Nat) :=
  if i<m then f i else m+f (i-m)-(i-m)

def push (f : Nat → Nat) (m x i : Nat) :=
  if i=m then vacancy (2*m) (holes f m) x else f i

theorem push_left (f : Nat → Nat) (m x i : Nat) (hi : i<m) :
    push f m x i ≠ push f m x m := by
  have e := vacancy_free (2*m) (holes f m) x i (by omega)
  simp only [holes,if_pos hi] at e
  simp [push,Nat.ne_of_lt hi]
  exact Ne.symm e

theorem push_right (f : Nat → Nat) (m x i : Nat) (hi : i<m) :
    i + push f m x m ≠ m + push f m x i := by
  have e := vacancy_free (2*m) (holes f m) x (m+i) (by omega)
  have u : holes f m (m+i) = m+f i-i := by
    simp [holes,show ¬m+i<m by omega,show m+i-m=i by omega]
  rw [u] at e
  simp [push,Nat.ne_of_lt hi]
  omega


/- 最后一步由最低位编码。前缀相同则这一步的孔位函数相同，
   因而这里既不需要选择公理，也不依赖槽位列表已排序。 -/
def build (r : Nat) : Nat → Nat → Nat → Nat
  | 0, _ => fun _ => 0
  | m+1, y => push (build r m (y/r)) m (y%r)

def Good (r m : Nat) (f : Nat → Nat) :=
  (∀ i, i<m → f i<3*r) ∧
  (∀ i j, i<m → j<m → f i=f j → i=j) ∧
  (∀ i j, i<m → j<m → i+f j=j+f i → i=j)

theorem good_push {f : Nat → Nat} {r m x : Nat}
    (h : Good r m f) (hm : m<r) (hx : x<r) : Good r (m+1) (push f m x) := by
  have keep (i : Nat) (hi : i<m) : push f m x i=f i := if_neg (Nat.ne_of_lt hi)
  refine ⟨?_,?_,?_⟩
  · intro i hi
    by_cases e : i=m
    · subst i
      rw [push,if_pos rfl]
      have := vacancy_le (2*m) (holes f m) x
      omega
    rw [keep _ (by omega)]
    exact h.1 _ (by omega)
  · intro i j hi hj e
    by_cases a : i=m
    · subst i
      by_cases b : j=m
      · exact b.symm
      exact False.elim (push_left f m x j (by omega) e.symm)
    by_cases b : j=m
    · subst j
      exact False.elim (push_left f m x i (by omega) e)
    rw [keep _ (by omega),keep _ (by omega)] at e
    exact h.2.1 _ _ (by omega) (by omega) e
  intro i j hi hj e
  by_cases a : i=m
  · subst i
    by_cases b : j=m
    · exact b.symm
    exact False.elim (push_right f m x j (by omega) e.symm)
  by_cases b : j=m
  · subst j
    exact False.elim (push_right f m x i (by omega) e)
  rw [keep _ (by omega),keep _ (by omega)] at e
  exact h.2.2 _ _ (by omega) (by omega) e

theorem good {r m : Nat} (h : m≤r) (y : Nat) : Good r m (build r m y) := by
  induction m generalizing y with
  | zero => exact ⟨by intros; omega,by intros; omega,by intros; omega⟩
  | succ m ih =>
    exact good_push (ih (by omega) (y/r)) h (Nat.mod_lt _ (by omega))

def choice (r : Nat) (y : Fin (r^r)) : Pick r :=
  let h := good (Nat.le_refl r) y.val
  ⟨build r r y.val,h.1,h.2.1,h.2.2⟩


theorem radix_lt {r m a : Nat} (h : a<r^(m+1)) : a/r < r^m := by
  have pos : 0<r := by
    by_cases z : 0<r
    · exact z
    rw [Nat.pow_succ,show r=0 by omega,Nat.mul_zero] at h
    omega
  rw [Nat.div_lt_iff_lt_mul pos]
  rw [Nat.pow_succ] at h
  exact h

theorem radix_eq {r a b : Nat} (q : a/r=b/r) (d : a%r=b%r) : a=b := by
  have ha := Nat.mod_add_div a r
  rw [q,d,Nat.mod_add_div] at ha
  exact ha.symm

theorem build_inj {r m a b : Nat} (ha : a<r^m) (hb : b<r^m)
    (h : ∀ i, i<m → build r m a i=build r m b i) : a=b := by
  induction m generalizing a b with
  | zero =>
    simp only [Nat.pow_zero] at ha hb
    omega
  | succ m ih =>
    have e : a/r=b/r := by
      apply ih (radix_lt ha) (radix_lt hb)
      intro i hi
      have u := h i (by omega)
      simpa [build,push,Nat.ne_of_lt hi] using u
    have eq := h m (by omega)
    simp [build,push,e] at eq
    exact radix_eq e (vacancy_inj _ _ eq)

theorem choice_inj {r : Nat} (a b : Fin (r^r))
    (h : ∀ i, i<r → (choice r a).f i=(choice r b).f i) : a=b :=
  Fin.ext (build_inj a.isLt b.isLt h)



def digit (b y : Nat) : Nat → Nat
  | 0 => y%b
  | i+1 => digit b (y/b) i

theorem digit_lt {b : Nat} (h : 0<b) (y i : Nat) : digit b y i<b := by
  induction i generalizing y with
  | zero => exact Nat.mod_lt _ h
  | succ _ ih => exact ih _

theorem digit_inj {r m a b : Nat} (ha : a<r^m) (hb : b<r^m)
    (h : ∀ i, i<m → digit r a i=digit r b i) : a=b := by
  induction m generalizing a b with
  | zero =>
    simp only [Nat.pow_zero] at ha hb
    omega
  | succ m ih =>
    exact radix_eq (ih (radix_lt ha) (radix_lt hb) (fun i hi => h (i+1) (by omega)))
      (h 0 (by omega))

theorem base_pos (r : Nat) : 0<r^r := by
  cases r with
  | zero => decide
  | succ r => exact Nat.pow_pos (by omega)

def stack (r p : Nat) (y : Fin ((r^r)^p)) (t : Nat) : Pick r :=
  choice r ⟨digit (r^r) y.val t,digit_lt (base_pos r) _ _⟩

theorem stack_inj {r p : Nat} (a b : Fin ((r^r)^p))
    (h : ∀ t i, t<p → i<r → (stack r p a t).f i=(stack r p b t).f i) : a=b := by
  apply Fin.ext
  apply digit_inj a.isLt b.isLt
  intro t ht
  exact congrArg Fin.val (choice_inj
    ⟨digit (r^r) a.val t,digit_lt (base_pos r) _ _⟩
    ⟨digit (r^r) b.val t,digit_lt (base_pos r) _ _⟩
    (fun i hi => h t i ht hi))


/- 换算成显式编码的总位数。对任意 n≥65536 即可，不用整除假设。 -/
theorem word {n w r : Nat} (wide : 2^w ≤ 2*(n*n)) (large : 8≤r)
    (close : n ≤ 16384*r) : 2^w ≤ r^13 := by
  have short : n ≤ r^6 := by
    rw [Nat.pow_succ]
    exact Nat.le_trans close (Nat.mul_le_mul_right _
      (Nat.le_trans (show 16384≤8^5 by decide) (Nat.pow_le_pow_left large _)))
  have sq := Nat.mul_le_mul short short
  rw [← Nat.pow_add] at sq
  exact Nat.le_trans wide (by
    rw [Nat.mul_comm 2,Nat.pow_succ r 12]
    exact Nat.mul_le_mul sq (by omega))

theorem exponential {n w : Nat} (big : 65536 ≤ n) (wide : 2^w ≤ 2*(n*n)) :
    2^(w*(n*n)) ≤ (((n/8192)^(n/8192))^(n/8192))^(2^34) := by
  let r := n/8192
  have h : 8≤r := by omega
  have close : n ≤ 16384*r := by omega
  have sq := Nat.mul_le_mul close close
  rw [Nat.mul_assoc 16384,Nat.mul_left_comm r,← Nat.mul_assoc] at sq
  calc
    2^(w*(n*n)) = (2^w)^(n*n) := Nat.pow_mul _ _ _
    _ ≤ (r^13)^(n*n) := Nat.pow_le_pow_left (word wide h close) _
    _ = r^(13*(n*n)) := (Nat.pow_mul _ _ _).symm
    _ ≤ r^((2^34)*(r*r)) := Nat.pow_le_pow_right (by omega)
      (Nat.le_trans (Nat.mul_le_mul_left 13 sq) (by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (by decide)))
    _ = ((r^r)^r)^(2^34) := by
      rw [Nat.mul_comm (2^34),Nat.pow_mul r (r*r),Nat.pow_mul r r r]

#print axioms choice_inj
#print axioms stack_inj
#print axioms exponential

end Loom
