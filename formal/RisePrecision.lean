-- SPDX-License-Identifier: MIT

-- 下界逐位增加，上界逐位减少。相对空隙小于等于 t / 2^k。
import RiseBits
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin.Temp.Rise
open Heat
set_option maxHeartbeats 1200000
noncomputable section
open Classical
variable {n L t a b r i j d B I : Nat} {V U : List (Normal n)} {x y : Normal n}
variable {A : Program B} {E s : Nat}
variable {p : Ramp} {k : Nat}

theorem inner (h : FullSet V) (m : x∈V) (p : Ramp) (t k : Nat) :
    low V p t k x + miss V p t k x ≤ Temp.mass t k := by
  rw [accounted h m,Temp.mass,budget]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _

theorem narrow (h : FullSet V) (m : x∈V) (p : Ramp) (t k : Nat) :
    2^k*high V p t k x ≤ 2^k*low V p t k x+t*Temp.mass t k := by
  have pk : 0<2^k := Nat.pow_pos (by decide)
  have count := Nat.mul_le_mul_left (4^t) (widen (2^k-1) t)
  rw [Nat.sub_add_cancel pk] at count
  have e : 2^k*Temp.mass t k ≤ 2^k*(low V p t k x+miss V p t k x)+t*Temp.mass t k := by
    rw [accounted h m,Temp.mass,budget,Nat.mul_pow,Nat.mul_pow]
    rw [Nat.mul_add] at count
    simp only [←Nat.mul_assoc,Nat.mul_comm (4^t)] at count ⊢
    exact count
  have a := inner h m p t k
  have b : 2^k*high V p t k x+2^k*miss V p t k x=2^k*Temp.mass t k := by
    rw [←Nat.mul_add,high,Nat.sub_add_cancel (by omega)]
  rw [Nat.mul_add] at e
  omega

def Seen (V : List (Normal n)) (p : Ramp) (r k : Nat) (x : Normal n) :=
  Temp.mass (ticks r) k<low V p (ticks r) k x*2^r

def Soon (V : List (Normal n)) (p : Ramp) (r : Nat) (x : Normal n) :=
  ∃ k, Seen V p r k x

theorem lasting (quick : Seen V p r k x) (step : k≤j) :
    Seen V p r j x := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le step
  clear step
  induction j with
  | zero => exact quick
  | succ j ih =>
    let i := k+j
    let t := ticks r
    have e : Temp.mass t (i+1)=2^t*Temp.mass t i := by
      rw [Temp.mass,Temp.mass,Nat.pow_succ,←Nat.mul_pow]
      congr 1; ac_rfl
    change Temp.mass t (i+1)<low V p t (i+1) x*2^r
    rw [e]
    apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left ih (Nat.pow_pos (by decide)))
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (double V p x t i).1

theorem same_bits (quick : ∀ x∈U, Soon V p r x) :
    ∃ k, ∀ x∈U, fast V (light p k) r x := by
  have all : ∃ k, ∀ x∈U, Seen V p r k x := by
    induction U with
    | nil => exact ⟨0,fun _ m => by contradiction⟩
    | cons x l ih =>
      obtain ⟨k,h⟩ := quick _ (List.mem_cons.mpr (.inl rfl))
      obtain ⟨j,e⟩ := ih (fun y m => quick _ (List.mem_cons.mpr (.inr m)))
      refine ⟨k+j,?_⟩
      intro y m
      rcases List.mem_cons.mp m with rfl|v
      · exact lasting h (by omega)
      exact lasting (e _ v) (by omega)
  obtain ⟨k,g⟩ := all
  exact ⟨k,fun x m => Nat.lt_of_lt_of_le (g x m)
    (Nat.mul_le_mul_right _ (lift_hit V p x (ticks r) k))⟩

#print axioms narrow
#print axioms same_bits

end
end Geo.Basin.Temp.Rise

