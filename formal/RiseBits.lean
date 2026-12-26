-- SPDX-License-Identifier: MIT

-- 每个时刻的接受率由一个二进制串表示。包含恒零、恒一和中途升温。
-- 先截断各串，未定比较可全部搁置，也可全部算作接受。
import RiseTotal
import RiseCompare
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin.Temp.Rise
open Heat
set_option maxHeartbeats 1200000
noncomputable section
open Classical
variable {n L t a b r i j d B I : Nat} {V U : List (Normal n)} {x y : Normal n}
variable {A : Program B} {E s : Nat}

structure Ramp where
  bit : Nat → Stream
  inc : ∀ i k, less (bit i) k≤less (bit (i+1)) k

def light (p : Ramp) (k : Nat) : Program (2^k) where
  a := fun i => less (p.bit i) k+1
  pos := fun _ => Nat.succ_pos _
  valid := by
    intro i
    change less (p.bit i) k+1≤2^k
    have eq := prefixes (p.bit i) k
    omega
  inc := fun i => Nat.succ_le_succ (p.inc i k)

def dark (V : List (Normal n)) (p : Ramp) (k : Nat) : Schedule (Normal n) :=
  fun i => Heat.jump V (less (p.bit i) k) (more (p.bit i) k)

def budget (k : Nat) := 4*(2^k-1)

def low (V : List (Normal n)) (p : Ramp) (t k : Nat) :=
  spend V (dark V p k) (target n) (budget k) t

def miss (V : List (Normal n)) (p : Ramp) (t k : Nat) :=
  escape V (dark V p k) (target n) t

def high (V : List (Normal n)) (p : Ramp) (t k : Nat) (x : Normal n) :=
  Temp.mass t k - miss V p t k x

variable {p : Ramp} {k : Nat}

theorem cost (h : FullSet V) (p : Ramp) (k i : Nat) :
    Row V (dark V p k i) (budget k) := by
  have c := row h (less (p.bit i) k) (more (p.bit i) k)
  rw [show less (p.bit i) k+more (p.bit i) k=2^k-1 from by
        have e := prefixes (p.bit i) k; omega] at c
  exact c

theorem accounted (h : FullSet V) (m : x∈V) (p : Ramp) (t k : Nat) :
    low V p t k x+miss V p t k x=(budget k)^t :=
  conserved (T:=dark V p k) h.1 (cost h p k) (target n) t m

theorem lift_jump {c a' b' : Nat} (V : List (Normal n)) (x y : Normal n)
    (la : c*a≤a') (lb : c*b≤b') :
    c*Heat.jump V a b x y ≤ Heat.jump V a' b' x y := by
  rw [Heat.jump,Heat.jump,Nat.mul_add,Nat.mul_left_comm c,
    Nat.mul_left_comm c (Heat.coeff V x y false)]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ la) (Nat.mul_le_mul_left _ lb)

theorem ignore (V : List (Normal n)) (p : Ramp) (k : Nat) :
    Covers (dark V p k) (mat V (light p k)) 1 := by
  intro i x y
  apply lift_jump
  · simp [light]; omega
  simp only [light,Nat.one_mul]
  have e := prefixes (p.bit i) k
  omega

theorem refine (V : List (Normal n)) (p : Ramp) (k : Nat) :
    Covers (dark V p k) (dark V p (k+1)) 2 := by
  intro i x y
  apply lift_jump
  · rw [less]; exact Nat.le_add_right _ _
  rw [more]; exact Nat.le_add_right _ _

theorem lift_hit (V : List (Normal n)) (p : Ramp) (x : Normal n) (t k : Nat) :
    low V p t k x≤success V (light p k) t x := by
  have b : 1*budget k≤4*2^k := by rw [budget,Nat.one_mul]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  simpa only [Nat.one_pow,Nat.one_mul] using
    lift_spend (ignore V p k) b V (target n) t x

theorem double (V : List (Normal n)) (p : Ramp) (x : Normal n) (t k : Nat) :
    2^t*low V p t k x≤low V p t (k+1) x ∧
    2^t*miss V p t k x≤miss V p t (k+1) x := by
  have b : 2*budget k≤budget (k+1) := by rw [budget,budget,Nat.pow_succ]; omega
  exact ⟨lift_spend (refine V p k) b V (target n) t x,
    lift_escape (refine V p k) V (target n) t x⟩

#print axioms lift_hit
#print axioms double

end
end Geo.Basin.Temp.Rise

