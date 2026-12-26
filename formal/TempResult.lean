-- SPDX-License-Identifier: MIT

-- 先选一个可解盘面，再允许观察盘面后选择任意固定接受率 a/(a+b)。
import TempCost
import TempOrder
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin.Temp
open Heat
set_option maxHeartbeats 1200000
noncomputable section
open Classical
variable {n L t a b r : Nat} {V U : List (Normal n)} {x y : Normal n}

theorem uniform {s : Nat} (h : FullSet V) (large : 128≤L) (lower : 2^L≤n) (upper : n<2^(L+1))
    (sizes : Heat.Bounds n L r s) (uniq : Distinct U)
    (size : s^r≤U.length) (inc : ∀ x∈U, x∈V)
    (home : ∀ x∈U, Bottom.ready x) (e : ∀ x∈U, score n x=2*r)
    (time : t+1≤2^(r/2)) :
    ∃ x∈U, ∀ a b, 0<a+b → wins V t x a b*2^r≤(4*(a+b))^t := by
  have ne : U≠[] := by
    have pos : 0<s^r := Nat.pow_pos sizes.base
    intro empty
    rw [empty,List.length_nil] at size
    omega
  obtain ⟨x,m,average⟩ := independent V U ne t
  refine ⟨x,m,?_⟩
  intro a b den
  rcases Nat.le_total (a*a*(2^26*n)) ((a+b)*(a+b)*L) with chill|warm
  · have ps : 0<score n x := by
      rw [e x m]
      exact Nat.mul_pos (by decide) sizes.positive
    exact Heat.cold sizes.high time
      (cold_event h (inc x m) (home x m) ps den large lower upper chill t)
  have pos : 0<L := by omega
  have pa : 0<a := by
    have pb := Nat.mul_pos (Nat.mul_pos den den) pos
    rcases Nat.eq_zero_or_pos a with zero|p
    · subst a
      simp only [Nat.zero_mul] at warm
      omega
    exact p
  exact Heat.hot_count den time (Heat.hot_scale pos sizes.enough warm)
    (Nat.le_trans (Nat.mul_le_mul_right _ size) (average a b))
    (hot_event h sizes.big pa b t uniq inc e)

def Slow (x : Normal n) (r : Nat) :=
  ∀ V, FullSet V → ∀ a b, 0<a+b →
    wins V (ticks r) x a b * 2^r ≤ (4*(a+b))^(ticks r)

theorem hard (large : 128≤L) (lower : 2^L≤n) (upper : n<2^(L+1)) :
    let r := groups n L
    n*L≤r*2^36 ∧ r*2^34≤n*L ∧ 0<r ∧
    ∃ x : Normal n, Filled n x ∧ Bottom.ready x ∧ score n x=2*r ∧
      (∀ i, weight (rowGoal n) x i≤1) ∧
      (∀ y, RealEdge n x y → score n y=score n x+1) ∧
      (∀ k, Walk (RealEdge n) x k (rowGoal n) → 4*r+2*(n/2-1)≤k) ∧
      (∃ k, k≤2816*n*r ∧ Walk (RealEdge n) x k (rowGoal n)) ∧
      Slow x r := by
  let r := groups n L
  have sizes := Heat.bounds large lower
  obtain ⟨V,h⟩ := full_exists n
  obtain ⟨U,d,len,facts⟩ := family_bounds large lower
  have inc (x) (m : x∈U) := (h.2 x).2 (facts x m).1
  have eq (x) (m : x∈U) := (facts x m).2.2.1
  have time : ticks r+1≤2^(r/2) := Nat.le_of_eq (Heat.width r)
  obtain ⟨x,m,slow⟩ := uniform h large lower upper sizes d (Nat.le_of_eq len.symm) inc
    (fun x k => (facts x k).2.1) eq time
  obtain ⟨ox,home,e,near,strict,far,path⟩ := facts x m
  refine ⟨sizes.low,sizes.high,sizes.positive,x,ox,home,e,near,strict,far,path,?_⟩
  intro W k a b den
  rw [←same_wins h k (inc x m)]
  exact slow a b den

#print axioms uniform
#print axioms hard

end
end Geo.Basin.Temp

