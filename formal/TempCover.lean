-- SPDX-License-Identifier: MIT

-- 给出两组嵌套的有理端点。未判定比较的全部结果都判为命中时仍有统一的上界。
import TempBits
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin.Temp
open Heat
set_option maxHeartbeats 1200000
noncomputable section
open Classical
variable {n L t a b r : Nat} {V U : List (Normal n)} {x y : Normal n}

variable {k d : Nat} {p : Stream}

theorem widen (d t : Nat) :
    (d+1)*(d+1)^t ≤ (d+1)*d^t + t*(d+1)^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc
      _ = ((d+1)*(d+1)^t)*(d+1) := by rw [Nat.pow_succ,Nat.mul_assoc]
      _ ≤ ((d+1)*d^t + t*(d+1)^t)*(d+1) := Nat.mul_le_mul_right _ ih
      _ = (d+1)*d^(t+1)+t*(d+1)^(t+1)+d^t*(d+1) := by
        rw [Nat.pow_succ,Nat.pow_succ,Nat.add_mul, Nat.mul_assoc t]
        rw [Nat.mul_add ((d+1)*d^t) d 1,Nat.mul_one]
        rw [Nat.mul_assoc (d+1) (d^t),Nat.mul_comm (d+1) (d^t)]
        ac_rfl
      _ ≤ (d+1)*d^(t+1)+t*(d+1)^(t+1)+(d+1)^t*(d+1) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_left (Nat.le_succ d) t)) _
      _ = _ := by rw [←Nat.pow_succ,Nat.add_assoc,Nat.succ_mul t]

def mass (t k : Nat) := (4*2^k)^t
def lower (V : List (Normal n)) (x : Normal n) (p : Stream) (t k : Nat) :=
  wins V t x (less p k) (more p k)
def blocked (V : List (Normal n)) (x : Normal n) (p : Stream) (t k : Nat) :=
  fails V t x (less p k) (more p k)
def upper (V : List (Normal n)) (x : Normal n) (p : Stream) (t k : Nat) :=
  mass t k - blocked V x p t k

theorem endpoints (h : FullSet V) (m : x∈V) (p : Stream) (t k : Nat) :
    lower V x p t k+blocked V x p t k=(4*(less p k+more p k))^t ∧
    lower V x p t k+blocked V x p t k ≤ mass t k := by
  have eq : lower V x p t k+blocked V x p t k=(4*(less p k+more p k))^t :=
    split_mass h m t _ _
  refine ⟨eq,?_⟩
  rw [eq,mass]
  have e := prefixes p k
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) t

theorem covered (h : FullSet V) (m : x∈V) (p : Stream) (t k c : Nat) :
    c*upper V x p t k+c*blocked V x p t k=c*mass t k := by
  have z := (endpoints h m p t k).2
  rw [upper,←Nat.mul_add,Nat.sub_add_cancel (by omega)]

theorem nest (h : FullSet V) (m : x∈V) (p : Stream) (t k : Nat) :
    mass t (k+1)=2^t * mass t k ∧
    2^t * lower V x p t k≤lower V x p t (k+1) ∧
    lower V x p t (k+1)≤upper V x p t (k+1) ∧
    upper V x p t (k+1)≤2^t * upper V x p t k := by
  have grow : mass t (k+1)=2^t * mass t k := by
    rw [mass,mass,Nat.pow_succ,←Nat.mul_pow]
    congr 1
    ac_rfl
  refine ⟨grow,refine_bits p k (wins_poly V x t),?_,?_⟩
  · exact Nat.le_sub_of_add_le (endpoints h m p t (k+1)).2
  have more : 2^t * blocked V x p t k≤blocked V x p t (k+1) :=
    refine_bits p k (fails_poly V x t)
  have a := covered h m p t k (2^t)
  have b := covered h m p t (k+1) 1
  simp only [Nat.one_mul,grow] at b
  omega

theorem slack (h : FullSet V) (m : x∈V) (p : Stream) (t k : Nat) :
    2^k*upper V x p t k≤2^k*lower V x p t k + t*mass t k := by
  have count := Nat.mul_le_mul_left (4^t) (widen (less p k+more p k) t)
  rw [prefixes] at count
  have eq := (endpoints h m p t k).1
  have le : 2^k*mass t k ≤ 2^k*(lower V x p t k+blocked V x p t k)+t*mass t k := by
    rw [eq,mass,Nat.mul_pow,Nat.mul_pow]
    rw [Nat.mul_add] at count
    simp only [←Nat.mul_assoc,Nat.mul_comm (4^t)] at count ⊢
    exact count
  have a := covered h m p t k (2^k)
  rw [Nat.mul_add] at le
  omega

#print axioms nest
#print axioms slack

end
end Geo.Basin.Temp

