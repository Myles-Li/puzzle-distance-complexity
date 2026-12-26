-- SPDX-License-Identifier: MIT
-- 在一个二进制长度区间内选择相邻的 w+1 种边长，使它们的 a 次幂
-- 同时落在 [5·2^(ar)/4, 3·2^(ar)/2]。取整和误差均用整数处理。
import AdviceSharp
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
namespace SizeGate.Diagonal.Grid
variable {a r x y z b j w : Nat}

theorem loss (le : x≤y) (cover : y≤x+w) (a : Nat) :
    y^(a+1)≤x^(a+1)+(a+1)*w*y^a := by
  induction a with
  | zero => simpa using cover
  | succ a ih =>
    have prev := Nat.mul_le_mul_right y ih
    rw [Nat.add_mul,Nat.mul_assoc ((a+1)*w) (y^a) y,← Nat.pow_succ y a] at prev
    simp only [Nat.succ_eq_add_one] at prev
    have final := Nat.mul_le_mul_left (x^(a+1)) cover
    rw [Nat.mul_add] at final
    have gap := Nat.mul_le_mul_right w (Nat.pow_le_pow_left le (a+1))
    rw [Nat.pow_succ y (a+1),Nat.pow_succ x (a+1),Nat.succ_mul (a+1),Nat.add_mul,
        Nat.mul_comm w (y^(a+1))]
    omega

-- 在自然数闭区间中从大到小找首个未越过上界的整数。
def last (a B : Nat) : Nat → Nat
  | 0 => 0
  | h+1 => if 2*(h+1)^a≤B then h+1 else last a B h

theorem last_spec (ha : 0<a) (B h : Nat) :
    last a B h≤h ∧ 2*(last a B h)^a≤B ∧
    ∀ x, x≤h → 2*x^a≤B → x≤last a B h := by
  induction h with
  | zero => simp [last,Nat.zero_pow ha]
  | succ h ih =>
    rw [last]
    split
    · rename_i good
      exact ⟨Nat.le_refl _,good,fun _ le _ => le⟩
    rename_i bad
    refine ⟨Nat.le_succ_of_le ih.1,ih.2.1,?_⟩
    intro x le ok
    have ne : x≠h+1 := fun eq => bad (eq ▸ ok)
    exact ih.2.2 _ (by omega) ok

def peak (a r : Nat) := last a (3*2^(a*r)) (2^(r+1))
theorem peak_spec (ha : 2≤a) (r : Nat) :
    2^r≤peak a r ∧ peak a r<2^(r+1) ∧
    2*(peak a r)^a≤3*2^(a*r) ∧ 3*2^(a*r)<2*(peak a r+1)^a := by
  have p : 0<2^(a*r) := Nat.pow_pos (by decide)
  have roof : 2≤2^a := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤a)
  have high := Nat.mul_le_mul_left (2^(a*r)) roof
  have e : (2^(r+1))^a=2^(a*r)*2^a := by
    rw [← Nat.pow_mul,Nat.mul_comm _ a,Nat.mul_succ,Nat.pow_add]
  have bad : 3*2^(a*r)<2*(2^(r+1))^a := by rw [e]; omega
  obtain ⟨le,small,mx⟩ := last_spec (show 0<a by omega) (3*2^(a*r)) (2^(r+1))
  unfold peak
  have lt : last a (3*2^(a*r)) (2^(r+1))<2^(r+1) := by
    apply Nat.lt_of_le_of_ne le
    intro eq
    rw [eq] at small
    omega
  refine ⟨mx _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)) ?_,lt,small,?_⟩
  · rw [← Nat.pow_mul,Nat.mul_comm r a]; omega
  apply Nat.lt_of_not_ge
  intro valid
  exact Nat.not_succ_le_self _ (mx _ lt valid)
end SizeGate.Diagonal.Grid

namespace SizeGate.Diagonal.Grid
variable {a r j w : Nat}
def start (a w : Nat) := 4*(a*(w+1))*2^(a-1)+w+4

theorem cost (ha : 2≤a) (stage : start a w≤r) :
    4*(a*(w+1)*(peak a r+1)^(a-1))≤2^(a*r) := by
  have height := (peak_spec ha r).2.1
  have big := small_two r
  have le : 4*(a*(w+1))*2^(a-1)≤2^r := by unfold start at stage; omega
  have mult := Nat.mul_le_mul_right ((2^r)^(a-1)) le
  rw [Nat.mul_assoc (4*(a*(w+1))),← Nat.mul_pow,Nat.mul_comm 2 (2^r),
    ← Nat.pow_succ,← rate_scale ha] at mult
  rw [← Nat.mul_assoc 4]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left height _)) mult

theorem window (ha : 2≤a) (stage : start a w≤r) (slot : j≤w) :
    let n := peak a r-j
    2≤n ∧ 2^r≤n ∧ n<2^(r+1) ∧ 5*2^(a*r)≤4*n^a ∧ 2*n^a≤3*2^(a*r) := by
  obtain ⟨_,hi,small,big⟩ := peak_spec ha r
  have enough := small_two r
  have price := cost ha stage
  let n := peak a r-j
  have near : peak a r+1≤n+(w+1) := by dsimp only [n]; omega
  have down : n≤peak a r := Nat.sub_le _ _
  have trunc := loss (Nat.le_succ_of_le down) near (a-1)
  rw [Nat.sub_add_cancel (show 1≤a by omega)] at trunc
  simp only [Nat.succ_eq_add_one] at trunc
  have lower : 5*2^(a*r)≤4*n^a := by omega
  have upper := Nat.pow_le_pow_left down a
  have hd : 2^r≤n := by
    apply Nat.le_of_not_gt
    intro bad
    have p := Nat.pow_le_pow_left (Nat.le_of_lt bad) a
    rw [← Nat.pow_mul,Nat.mul_comm r a] at p
    omega
  have large : 2≤n := by
    have st : 4≤start a w := Nat.le_add_left _ _
    exact Nat.le_trans (by decide : 2≤4) (Nat.le_trans st
      (Nat.le_trans stage (Nat.le_trans (Nat.le_of_lt enough) hd)))
  have top : 2*n^a≤3*2^(a*r) := by omega
  exact ⟨large,hd,Nat.lt_of_le_of_lt down hi,lower,top⟩

end SizeGate.Diagonal.Grid
#print axioms SizeGate.Diagonal.Grid.peak_spec
#print axioms SizeGate.Diagonal.Grid.window
