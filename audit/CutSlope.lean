-- SPDX-License-Identifier: MIT
-- 在两个不相交的边长区间之间取一个单位割线。左右各自的差分控制同号和异号横移。
import CutSelect
set_option maxHeartbeats 1100000
namespace LiteralLength
variable {D : Int → Int} {a b x y X Y c L U : Int}

def slope (D : Int → Int) (x : Int) := D (x+1)-D x

def Rising (D : Int → Int) (L U : Int) :=
  ∀ x y, L≤x → x≤y → y<U → slope D x≤slope D y

def Falling (D : Int → Int) (L U : Int) :=
  ∀ x y, L≤x → x≤y → y<U → slope D y≤slope D x

def Shape (D : Int → Int) (L U : Int) := Rising D L U ∨ Falling D L U

theorem integral (xy : x≤y) (q : ∀ z, x≤z → z<y → slope D z≤a) :
    D y-D x≤a*(y-x) := by
  have run (n : Nat) (endpt : x+n≤y) : D (x+n)-D x≤a*(n:Int) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Int.ofNat_succ,←Int.add_assoc,Int.mul_add,Int.mul_one]
      have h := q (x+n) (by omega) (by omega)
      unfold slope at h
      have := ih (by omega)
      omega
  have e : (↑(y-x).natAbs:Int)=y-x := by omega
  have h := run (y-x).natAbs (by omega)
  rwa [e,show x+(y-x)=y by omega] at h

theorem integral_rev (xy : y≤x) (q : ∀ z, y≤z → z<x → a≤slope D z) :
    D y-D x≤a*(y-x) := by
  have h := integral (D:=fun z => -D z) (a:=-a) xy (by
    intro z h g
    have t := q z h g
    unfold slope at *
    dsimp only
    omega)
  dsimp only at h
  rw [Int.neg_mul] at h
  rw [show y-x= -(x-y) by omega,Int.mul_neg]
  omega

theorem bridge (shape : Shape D L U)
    (p : L≤x ∧ x≤c ∧ L≤y ∧ y≤c)
    (q : c<X ∧ X≤U ∧ c<Y ∧ Y≤U)
    (move : y-x=Y-X) :
    D y-D x≤slope D c*(y-x) ∨ D Y-D X≤slope D c*(Y-X) := by
  rcases shape with up|down
  · by_cases h : x≤y
    · exact .inl (integral h (fun z _ _ => up z c (by omega) (by omega) (by omega)))
    exact .inr (integral_rev (by omega) (fun z _ _ => up c z (by omega) (by omega) (by omega)))
  by_cases h : x≤y
  · exact .inr (integral (by omega) (fun z _ _ => down c z (by omega) (by omega) (by omega)))
  exact .inl (integral_rev (by omega) (fun z _ _ => down z c (by omega) (by omega) (by omega)))

end LiteralLength
#print axioms LiteralLength.bridge
