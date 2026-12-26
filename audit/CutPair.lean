-- SPDX-License-Identifier: MIT
-- 同一凸段或凹段中有两个高位背景，低位自由变量的结果在各背景内分离单取、双取。
import CutSlope
set_option maxHeartbeats 1400000
namespace LiteralLength
variable {D : Int → Int} {a b L U N M c : Int} {F G : Field} {s u r : Nat}

def read (F : Field) (s i : Nat) := coeff F i s

structure Profile (D : Int → Int) (b : Int) (F G : Field) (s u r : Nat) (L U N : Int) : Prop where
  single : ∀ i, i<r → L≤N+read F s i ∧ N+read F s i≤U
  both : ∀ i j, i<r → j<r → i≠j →
    L≤N+read F s i+read F s j ∧ N+read F s i+read F s j≤U
  cmp : ∀ i j k, i<r → j<r → k<r → j≠k →
    D (N+read F s i)-b*read G u i <
      D (N+read F s j+read F s k)-b*(read G u j+read G u k)

theorem line_lt (X Y Z x y z : Int)
    (p : D (N+X)-b*x<D (N+Y+Z)-b*(y+z))
    (h : D (N+Y+Z)-D (N+X)≤a*(N+Y+Z-(N+X))) :
    weight a b X x < weight a b Y y + weight a b Z z := by
  unfold weight
  rw [Int.mul_add] at p
  rw [show N+Y+Z-(N+X)=Y+Z-X by omega,Int.mul_sub,Int.mul_add] at h
  omega

theorem pair_slope (shape : Shape D L U)
    (p : Profile D b F G s u r L c N)
    (q : Profile D b F G s u r (c+1) U M) :
    Separates (score F G s u (slope D c) b) r := by
  intro i j k hi hj hk ne
  have one := p.single i hi
  have two := p.both j k hj hk ne
  have o := q.single i hi
  have t := q.both j k hj hk ne
  rcases bridge (x:=N+read F s i) (y:=N+read F s j+read F s k)
    (X:=M+read F s i) (Y:=M+read F s j+read F s k) (c:=c) shape
    (by omega) (by omega) (by omega) with h|h
  · exact line_lt _ _ _ _ _ _ (p.cmp i j k hi hj hk ne) h
  exact line_lt _ _ _ _ _ _ (q.cmp i j k hi hj hk ne) h

theorem two_profiles (shape : Shape D L U)
    (p : Profile D b F G s u r L c N)
    (q : Profile D b F G s u r (c+1) U M)
    (ord : Ordered F s r) (nz : b≠0) (hr : 2≤r) :
    (r-5)*(r-4)≤64*(s+u) :=
  linear (pair_slope shape p q) ord nz hr

end LiteralLength
#print axioms LiteralLength.two_profiles
