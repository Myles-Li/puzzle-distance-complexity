-- SPDX-License-Identifier: MIT

-- 任意固定无限二进制串 p 作为概率。一次比较需要多少位不受限制，
-- 每次又都是独立的随机串。上下包络按允许的比较精度 k 嵌套。
import TempCover
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin.Temp
open Heat
set_option maxHeartbeats 1200000
noncomputable section
open Classical
variable {n L t a b r : Nat} {V U : List (Normal n)} {x y : Normal n}

def Coarse (V : List (Normal n)) (x : Normal n) (p : Stream) (r k : Nat) :=
  let t := ticks r
  2^r*(2^k*upper V x p t k) ≤ (2^k+2^r*t)*mass t k

theorem coarse (h : FullSet V) (m : x∈V) (good : Slow x r) (p : Stream)
    {k : Nat} (pos : 1≤k) : Coarse V x p r k := by
  let t := ticks r
  have gt : 1<2^k := Nat.lt_of_lt_of_le (show 1<2^1 by decide)
    (Nat.pow_le_pow_right (by decide) pos)
  have e := prefixes p k
  have chosen := good V h (less p k) (more p k) (by omega)
  have bound : 2^r*lower V x p t k ≤ mass t k := by
    rw [Nat.mul_comm,lower]
    refine Nat.le_trans chosen ?_
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) t
  unfold Coarse
  calc
    _ ≤ 2^r*(2^k*lower V x p t k+t*mass t k) :=
      Nat.mul_le_mul_left _ (slack h m p t k)
    _ = 2^k*(2^r*lower V x p t k)+(2^r*t)*mass t k := by rw [Nat.mul_add]; ac_rfl
    _ ≤ _ := by rw [Nat.add_mul]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ bound) _

-- 对每个精度 j，证出从某项起都在 2^(-r)+2^(-j) 内。
def RealSlow (x : Normal n) (r : Nat) :=
  ∀ V, FullSet V → ∀ p : Stream, ∀ j k : Nat, r/2+j+1≤k →
  let t := ticks r
  2^r*(2^j*upper V x p t k) ≤ (2^j+2^r)*mass t k

theorem rounding {j k t c v m : Nat}
    (le : c*(2^k*v)≤(2^k+c*t)*m)
    (small : 2^j*t≤2^k) :
    c*(2^j*v) ≤ (2^j+c)*m := by
  apply Nat.le_of_mul_le_mul_left _ (show 0<2^k by exact Nat.pow_pos (by decide))
  calc
    _ = 2^j*(c*(2^k*v)) := by ac_rfl
    _ ≤ 2^j*((2^k+c*t)*m) := Nat.mul_le_mul_left _ le
    _ = (2^j*2^k+c*(2^j*t))*m := by rw [←Nat.mul_assoc  (2^j),Nat.mul_add]; ac_rfl
    _ ≤ (2^j*2^k+c*2^k)*m := Nat.mul_le_mul_right _
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ small) _)
    _ = _ := by rw [←Nat.add_mul]; ac_rfl

theorem binary (filled : Filled n x) (good : Slow x r) : RealSlow x r := by
  intro V h p j k wide
  refine rounding (coarse h ((h.2 x).2 filled) good p (by omega)) ?_
  have small : ticks r≤2^(r/2) := by rw [←Heat.width r]; omega
  apply Nat.le_trans (Nat.mul_le_mul_left _ small)
  rw [←Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem real_typical (large : 128≤L) (lo : 2^L≤n) (hi : n<2^(L+1)) :
    let r := groups n L
    let s := options n L
    let W := Heat.members n r (4*s)
    let B := W.filter (fun x => @decide (¬RealSlow x r) (Classical.propDecidable _))
    B.length*4^r<W.length := by
  let r := groups n L
  let s := options n L
  let W := Heat.members n r (4*s)
  let B := W.filter (fun x => @decide (¬RealSlow x r) (Classical.propDecidable _))
  obtain ⟨d,len,_,facts⟩ := typical large lo hi
  have mem (x) : x∈B ↔ x∈W ∧ ¬RealSlow x r := member (V:=W) (p:=fun x => ¬RealSlow x r)
  have clean : Distinct B := precise W (fun x => ¬RealSlow x r) d
  have loss : B.length<s^r := by
    refine small_bad large lo hi (Heat.bounds large lo) clean ?_ ?_
    · intro x m
      obtain ⟨ok,c,v,_⟩ := facts x ((mem x).mp m).1
      exact ⟨ok,c,v⟩
    intro x m g
    obtain ⟨mx,no⟩ := (mem x).mp m
    exact no (binary (facts x mx).1 g)
  simp only [len,Nat.mul_pow]
  rw [Nat.mul_comm]
  exact Nat.mul_lt_mul_of_pos_left loss (Nat.pow_pos (by decide))

#print axioms coarse
#print axioms binary
#print axioms real_typical

end
end Geo.Basin.Temp

