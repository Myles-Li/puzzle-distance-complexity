-- SPDX-License-Identifier: MIT
-- 所有尺度的次高斯界。给出有效波动长度 294000 n² s，并对超过棋盘尺寸的 s 单独排除事件。
import AvgBoth
import AvgStable
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace BoardSpread
open SharedLine SlideCore ExactShift Freight SharedGrid SampleFlux

open SlideCore.Finishing
variable {n M s q q' : Nat} {B : Nat → Board} {F : Board → Nat} {A C : Board}

theorem dev_mono (n M : Nat) (B : Nat → Board) (F : Board → Nat) (h : q≤q') :
    deviation n M B F q' ≤ deviation n M B F q := by
  apply weighted_limit
  intro _ _
  have := Nat.mul_le_mul_left (readers n M B) h
  split <;> split <;> omega

theorem range_all (h : stable n F) (a : Regular n A) (wa : wins n A)
    (c : Regular n C) (wc : wins n C) : F A≤F C+unit n*(n*n) := by
  have cover : diff (area n n) A C := by
    intro x ne
    apply (amem _ _ _).mpr
    by_cases e : A x=x
    · exact c.ok _ (fun eq => ne (e.trans eq.symm))
    exact a.ok _ e
  refine Nat.le_trans (h _ _ a wa c wc _ cover) ?_
  rw [alen]
  have := Nat.zero_le (n*n)
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

theorem beyond (hn : 5≤n) (r : Roster (Regular n) M B) (h : stable n F)
    (big : unit n*(n*n)<q) : upper n M B F q=0 := by
  unfold upper weighted
  refine Eq.trans (total_change M (g:=fun _ => 0) ?_) (zero_total _)
  intro i hi
  by_cases w : wins n (B i)
  · have sum : readers n M B*F (B i)≤weighted n M B F+readers n M B*(unit n*(n*n)) := by
      rw [←legal_sum]
      unfold readers weighted
      rw [Nat.mul_comm,←total_mul]
      apply total_mono
      intro j hj
      rw [Nat.mul_comm (F (B i))]
      by_cases e : wins n (B j)
      · exact Nat.mul_le_mul_left _ (range_all h (r.ok _ hi) w (r.ok _ hj) e)
      simp [accept,e]
    have eq : 2*readers n M B=M := half_all hn r
    have more := Nat.mul_lt_mul_of_pos_left big (show 0<readers n M B by omega)
    change accept n (B i)*(if weighted n M B F+readers n M B*q≤readers n M B*F (B i)
      then 1 else 0)=0
    rw [if_neg (by omega),Nat.mul_zero]
  simp [accept,w]

def width (n s : Nat) := 294000*n^2*s

theorem subgaussian (hn : 5≤n) (r : Roster (Regular n) M B) (h : stable n F)
    (s : Nat) (pos : 0<s) :
    2^(s^2)*deviation n M B F (width n s) ≤ 8*readers n M B := by
  by_cases cap : n≤s
  · have high : unit n*(n*n)<width n s := by
      have p := Nat.mul_le_mul_left (n*n) cap
      have u := Nat.mul_pos (Nat.mul_pos (show 0<n by omega) (show 0<n by omega)) (show 0<n by omega)
      unfold unit width
      simp only [Nat.pow_two,Nat.mul_assoc] at p u ⊢
      omega
    have x := tails r F (width n s)
    rw [beyond hn r h high,beyond hn r (flip_stable h _) high] at x
    rw [Nat.eq_zero_of_le_zero x,Nat.mul_zero]
    exact Nat.zero_le _
  let z := n/s+1
  have rem := Nat.mod_add_div n s
  have lo := Nat.mod_lt n pos
  have low : n≤s*z := by dsimp only [z];rw [Nat.mul_succ];omega
  have high : s*z≤2*n := by dsimp only [z];rw [Nat.mul_succ];omega
  have room : n*n≤s^2*z^2 := by
    rw [←Nat.mul_pow,Nat.pow_two]
    exact Nat.mul_le_mul low low
  have shape : z*(2*s^2+s^2)+1≤7*(n*s) := by
    have e := Nat.mul_le_mul_right s high
    have nn : 0<n*s := Nat.mul_pos (by omega) pos
    rw [Nat.mul_comm s z,Nat.mul_assoc,Nat.mul_assoc 2] at e
    rw [show 2*s^2+s^2=3*(s*s) by rw [Nat.pow_two];omega,Nat.mul_left_comm z]
    omega
  have bound : unit n*(z*(2*s^2+s^2)+1)≤width n s := by
    refine Nat.le_trans (Nat.mul_le_mul_left _ shape) (Nat.le_of_eq ?_)
    unfold unit width
    rw [Nat.pow_two,Nat.mul_left_comm (42000*n) 7]
    simp only [Nat.mul_assoc]
    rw [←Nat.mul_assoc 7 42000]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (dev_mono n M B F bound))
    (two_sides hn r h (Nat.zero_lt_succ _) room _)

end BoardSpread
#print axioms BoardSpread.subgaussian
