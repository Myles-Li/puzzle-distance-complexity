-- SPDX-License-Identifier: MIT
-- 当共同斜率分离所有单取与双取，除一个最小项外的误差都可相互比较。
import CutWindow
set_option maxHeartbeats 1400000
namespace LiteralLength
variable {a b x y z w : Int} {F G : Field} {s u i j n H : Nat}

def weight (a b x z : Int) := a*x-b*z

theorem identity (a b x y z w : Int) :
    b*(z*y-x*w)=x*weight a b y w-y*weight a b x z := by
  simp only [weight,Int.mul_sub,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
  omega

theorem span (large : 4*y.natAbs ≤ x.natAbs)
    (hx : (weight a b x z).natAbs≤H)
    (hy : (weight a b y w).natAbs≤H)
    (hi : H≤2*(weight a b y w).natAbs) :
    x.natAbs*H ≤ 4*(b.natAbs*(z*y-x*w).natAbs) ∧
    4*(b.natAbs*(z*y-x*w).natAbs) ≤ 5*(x.natAbs*H) := by
  rw [←Int.natAbs_mul,identity a]
  have v := Nat.mul_le_mul_left x.natAbs hy
  have q := Nat.mul_le_mul_left x.natAbs hi
  have g := Nat.mul_le_mul large hx
  rw [Nat.mul_left_comm x.natAbs 2,←Int.natAbs_mul] at q
  rw [←Int.natAbs_mul] at v
  rw [Nat.mul_assoc,←Int.natAbs_mul] at g
  omega

def score (F G : Field) (s u : Nat) (a b : Int) (i : Nat) :=
  weight a b (coeff F i s) (coeff G i u)

theorem quadratic (nz : b≠0) (pos : 0<H)
    (live : ∀ i, i<n → 0<(coeff F i s).natAbs)
    (ordered : ∀ i j, i<n → j+4≤i → 4*(coeff F j s).natAbs≤(coeff F i s).natAbs)
    (bottom : ∀ i, i<n → H≤2*(score F G s u a b i).natAbs)
    (top : ∀ i, i<n → (score F G s u a b i).natAbs≤H) :
    (n-4)*(n-3) ≤ 64*(s+u) := by
  apply squared (F:=F) (G:=G)
  intro i hi
  apply bill (by omega : 0<b.natAbs) (Nat.mul_pos (live i hi) pos)
  intro j hj
  exact span (ordered i j hi (by omega)) (top i hi)
    (top j (by omega)) (bottom j (by omega))

end LiteralLength
#print axioms LiteralLength.quadratic
