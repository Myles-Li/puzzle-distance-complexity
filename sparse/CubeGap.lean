-- SPDX-License-Identifier: MIT
-- 固定目标滑块的尺寸阈值中嵌入汉明重量门。只依赖 Lean 4.8 的 Init。
import Init
namespace CubeGap

/- U 表示目标八进制位的单位，w 为汉明重量。
   分三类记录混合乘积中位于目标位上方、正中和下方的项。
   先消去具体幂次，使三次展开和容错验证独立于指数构造。 -/
def high (p a x c : Nat) :=
  p*(p*p) + 3*(p*(p*(a+x))) + 3*(p*(a*a)) + 6*c

def tail (p a x e : Nat) := 6*e + 3*(p*(x*x)) + (a+x)^3

theorem expand (p a x c e w u : Nat)
    (h : p*(a*x) = c+w*u+e) :
    (p+(a+x))^3 = high p a x c + 6*(w*u) + tail p a x e := by
  have m : p*(a*x) = c+w*u+e := h
  simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] at m
  unfold high tail
  have three : ∀ y, 3*y = y + y + y := by intro y; omega
  have six : ∀ y, 6*y = y + y + y + y + y + y := by intro y; omega
  simp only [three, six]
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one, Nat.mul_add,
      Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  omega

-- 量化双向误差。即使最坏距离与纯算术立方相差 u，仍有 u 的宽裕。
theorem gap (d h w t u r : Nat) (hu : 0 < u) (hr : r ≤ u)
    (hl : h + 6*(w*u) + r ≤ d+u)
    (hh : d ≤ h + 6*(w*u) + r + u) :
    let k := h + 6*(t*u) + 3*u
    (w ≤ t → d+u ≤ k) ∧ (t < w → k+u ≤ d) ∧ (d ≤ k ↔ w ≤ t) := by
  dsimp only
  have a : w ≤ t → d+u ≤ h+6*(t*u)+3*u := by
    intro hw
    have hm := Nat.mul_le_mul_right u hw
    omega
  have b : t < w → h+6*(t*u)+3*u+u ≤ d := by
    intro ht
    have hm := Nat.mul_le_mul_right u (show t+1 ≤ w from ht)
    rw [Nat.succ_mul] at hm
    omega
  exact ⟨a,b,by omega⟩

theorem project (p a x c e w t u d : Nat)
    (h : p*(a*x) = c+w*u+e)
    (hu : 0 < u) (hr : tail p a x e ≤ u)
    (hl : (p+(a+x))^3 ≤ d+u) (hh : d ≤ (p+(a+x))^3 + u) :
    let k := high p a x c + 6*(t*u) + 3*u
    (w ≤ t → d+u ≤ k) ∧ (t < w → k+u ≤ d) ∧ (d ≤ k ↔ w ≤ t) := by
  rw [expand p a x c e w u h] at hl hh
  exact gap d _ w t u _ hu hr hl hh

/- 差唯一性。Q 取大于各平方的整数，mark = C + Q*i + i²。
   这是无素数依赖、三次长度的实现。二次长度的版本在正文另证。 -/
def mark (C Q i : Nat) := C + Q*i + i*i

theorem sqdiff (i r : Nat) :
    (i+r)*(i+r) = i*i + r*(i+(i+r)) := by
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  omega

theorem inc (C Q i r : Nat) :
    mark C Q (i+r) = mark C Q i + Q*r + r*(i+(i+r)) := by
  unfold mark
  rw [Nat.mul_add Q, sqdiff]
  omega

theorem decode (q r s a b : Nat) (ha : a<q) (hb : b<q)
    (h : q*r+a=q*s+b) : r=s := by
  have aux : ∀ i j, i < j → q*i+q ≤ q*j := by
    intro i j hij
    have hi := Nat.mul_le_mul_left q (show i+1 ≤ j from hij)
    rw [Nat.mul_succ] at hi
    exact hi
  by_cases h1 : r < s
  · have ht := aux r s h1
    omega
  by_cases h2 : s < r
  · have ht := aux s r h2
    omega
  omega

theorem unique_gap (C Q i j k l : Nat) (hi : i<j) (hk : k<l)
    (hj : j*j < Q) (hl : l*l < Q)
    (same : mark C Q j - mark C Q i = mark C Q l - mark C Q k) :
    i=k ∧ j=l := by
  let r := j-i
  let s := l-k
  have hr : i+r = j := by dsimp [r]; omega
  have hs : k+s = l := by dsimp [s]; omega
  have a := inc C Q i r
  have b := inc C Q k s
  have c := sqdiff i r
  have d := sqdiff k s
  rw [hr] at a c
  rw [hs] at b d
  rw [a,b,Nat.add_assoc,Nat.add_assoc (mark C Q k), Nat.add_sub_cancel_left,Nat.add_sub_cancel_left] at same
  have e : Q*r+r*(i+j) = Q*s+s*(k+l) := same
  rw [c] at hj
  rw [d] at hl
  have h1 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hj
  have h2 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hl
  have hrs := decode Q r s (r*(i+j)) (s*(k+l)) h1 h2 e
  rw [← hrs] at e
  have pe : r*(i+j) = r*(k+l) := by omega
  have hpos : 0 < r := by omega
  have sum : i+j=k+l := Nat.eq_of_mul_eq_mul_left hpos pe
  omega

#print axioms expand
#print axioms gap
#print axioms project
#print axioms unique_gap
end CubeGap
