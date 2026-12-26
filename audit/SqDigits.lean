-- 三次展开中高于、等于、低于指定数位的混合乘积及各自的估计。
import SqBase
set_option maxHeartbeats 1750000
noncomputable section
namespace SquareProjection
open SharedLine CubeGap
open WeightProjection (Bits Binary)
variable {m r i j : Nat} {x : Bits}

def ap (m r j : Nat) := S m r + f m j
def xp (m r i : Nat) := S m r - f m i
def cp (m r i j : Nat) := H m r + (ap m r j + xp m r i)

def A (m r : Nat) := total m (fun j => base m r ^ ap m r j)
def X (m r : Nat) (x : Bits) := total m (fun i => x i * base m r ^ xp m r i)
def mixed (m r : Nat) (x : Bits) (i j : Nat) := x i * base m r ^ cp m r i j
def C (m r : Nat) (x : Bits) :=
  total m (fun i => total m (fun j => if i<j then mixed m r x i j else 0))
def Z (m r : Nat) (x : Bits) :=
  total m (fun i => total m (fun j => if j<i then mixed m r x i j else 0))
def dim (m r : Nat) (x : Bits) := P m r + (A m r + X m r x)
def threshold (m r t : Nat) (x : Bits) :=
  high (P m r) (A m r) (X m r x) (C m r x) + 6*(t*U m r) + 3*U m r

theorem sum_le {f : Nat → Nat} {c : Nat} (h : ∀ i, i<m → f i ≤ c) :
    total m f ≤ m*c := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    rw [total,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h m (by omega))

theorem sum_spot (hi : i<m) (c : Nat) :
    total m (fun j => if j=i then c else 0) = c := by
  have e := total_mul m c (fun j => if j=i then 1 else 0)
  simp only [one_cell,if_pos hi,Nat.mul_one] at e
  refine Eq.trans (total_change m ?_) e
  intro j _
  split <;> simp

theorem products (m r : Nat) (x : Bits) :
    P m r * (A m r * X m r x) = total m (fun i => total m (mixed m r x i)) := by
  rw [←Nat.mul_assoc, X, ←total_mul]
  apply total_change
  intro i _
  rw [Nat.mul_right_comm, A, ←total_mul]
  apply total_change
  intro j _
  simp only [mixed,P,cp,Nat.pow_add,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc]

theorem cp_eq (hi : i < m) (r j : Nat) :
    cp m r i j + f m i = E m r + f m j := by
  have := mark_small hi r
  unfold cp ap xp E
  omega

theorem split_products (m r : Nat) (x : Bits) :
    P m r * (A m r * X m r x) = C m r x + total m x * U m r + Z m r x := by
  rw [products,C,Z,Nat.mul_comm (total m x),←total_mul,←total_add,←total_add]
  apply total_change
  intro i hi
  rw [←sum_spot hi (U m r*x i),←total_add,←total_add]
  apply total_change
  intro j _
  by_cases u : i < j
  · simp [u, show j ≠ i by omega,show ¬ j<i by omega]
  by_cases v : j < i
  · simp [u,v,show j ≠ i by omega]
  have : j=i := by omega
  subst j
  have h := cp_eq hi r i
  have same : cp m r i i = E m r := by omega
  simp [mixed,same,U,Nat.mul_comm]

theorem A_le (m r : Nat) : A m r ≤ m*base m r ^ (S m r + 3*G m) := by
  apply sum_le
  intro i hi
  exact powers (Nat.add_le_add_left (Nat.le_of_lt (mark_band hi).2) _) m r

theorem X_le (r : Nat) (hx : Binary m x) :
    X m r x ≤ m*base m r ^ (S m r - Q m) := by
  apply sum_le
  intro i hi
  have h := mark_pos hi
  have t := Nat.mul_le_mul_right (base m r ^ xp m r i) (hx i hi)
  rw [Nat.one_mul] at t
  exact Nat.le_trans t (powers (by unfold xp;omega) _ _)

theorem Z_le (r : Nat) (hx : Binary m x) :
    Z m r x ≤ (m*m)*base m r ^ (E m r - Q m) := by
  rw [Nat.mul_assoc]
  apply sum_le
  intro i hi
  apply sum_le
  intro j _
  split
  · rename_i hij
    have h := spaced hij m
    have a := cp_eq hi r j
    have t := Nat.mul_le_mul_right (base m r ^ cp m r i j) (hx i hi)
    rw [Nat.one_mul] at t
    exact Nat.le_trans t (powers (by omega) _ _)
  · exact Nat.zero_le _

theorem AX_le (r : Nat) (hx : Binary m x) :
    A m r + X m r x ≤ (2*m)*base m r ^ (S m r + 3*G m) := by
  have h := Nat.le_trans (X_le r hx)
    (Nat.mul_le_mul_left m (powers (show S m r - Q m ≤ S m r +3*G m by omega) m r))
  rw [Nat.mul_assoc]
  have a := A_le m r
  omega

theorem px2_le (r : Nat) (hx : Binary m x) :
    P m r * (X m r x * X m r x) ≤ (m*m)*base m r ^ (E m r - Q m) := by
  have h := X_le r hx
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul h h)) ?_
  rw [show P m r * (m * base m r ^ (S m r - Q m) * (m * base m r ^ (S m r - Q m))) =
      m*m * base m r ^ (H m r + ((S m r - Q m) + (S m r - Q m))) by
    simp only [P,Nat.pow_add,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc]]
  apply Nat.mul_le_mul_left
  apply powers
  have := height m r
  have := sizeG m
  have := bigG m
  unfold E
  omega

theorem ax3_le (r : Nat) (hx : Binary m x) :
    (A m r + X m r x)^3 ≤ (2*m)^3 * base m r ^ (E m r - Q m) := by
  refine Nat.le_trans (Nat.pow_le_pow_left (AX_le r hx) 3) ?_
  rw [Nat.mul_pow,←Nat.pow_mul]
  apply Nat.mul_le_mul_left
  apply powers
  have := height m r
  have := sizeG m
  have := bigG m
  omega

theorem big_poly (m r : Nat) :
    17*(m*m*m)+51*(m*m)+51*m+17 < base m r ^ Q m := by
  have h := big m r
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_add,Nat.add_mul,
    Nat.mul_one,Nat.mul_assoc] at h ⊢
  omega

theorem tail_le (r : Nat) (hx : Binary m x) :
    tail (P m r) (A m r) (X m r x) (Z m r x) ≤ U m r := by
  have hh := height m r
  have h := big_poly m r
  have nn := Nat.zero_le (m*m)
  have qg := bigG m
  have eq : (2*m)^3 = 8*(m*m*m) := by
    rw [Nat.mul_pow,show 2^3=8 by decide,Nat.pow_succ,Nat.pow_two]
  have coeff : 6*(m*m) + 3*(m*m) + (2*m)^3 ≤ base m r ^ Q m := by omega
  have bound := Nat.mul_le_mul_right (base m r ^ (E m r - Q m)) coeff
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 6,Nat.mul_assoc 3,
    ←Nat.pow_add,show Q m + (E m r-Q m) = E m r by omega] at bound
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left 6 (Z_le r hx)) (Nat.mul_le_mul_left 3 (px2_le r hx)))
      (ax3_le r hx)) bound

end SquareProjection

#print axioms SquareProjection.tail_le
