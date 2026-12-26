-- SPDX-License-Identifier: MIT

-- 只要坏盘多到可以组成一个足够大的子集，就能在这个子集里找到矛盾。
-- 这同时控制看过盘面再定的接受率和初盘抽样时失手的比例。
import TempResult
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin.Temp
open Heat
set_option maxHeartbeats 1200000
noncomputable section
open Classical
variable {n L t a b r : Nat} {V U : List (Normal n)} {x y : Normal n}

variable {s : Nat}

theorem small_bad (large : 128≤L) (lower : 2^L≤n) (upper : n<2^(L+1))
    (sizes : Heat.Bounds n L r s) (uniq : Distinct U)
    (facts : ∀ x∈U, Filled n x ∧ Bottom.ready x ∧ score n x=2*r)
    (fail : ∀ x∈U, ¬Slow x r) :
    U.length<s^r := by
  obtain ⟨V,h⟩ := full_exists n
  have inc (x) (m : x∈U) := (h.2 x).2 (facts x m).1
  apply Nat.lt_of_not_le
  intro len
  obtain ⟨x,m,slow⟩ := uniform h large lower upper sizes uniq len inc
    (fun x k => (facts x k).2.1) (fun x k => (facts x k).2.2)
    (Nat.le_of_eq (Heat.width r))
  apply fail x m
  intro W k a b den
  rw [←same_wins h k (inc x m)]
  exact slow a b den

theorem room4 (sizes : Heat.Bounds n L r s) (pos : 0<L) :
    r*(4*s)≤n/2*(n/2) := by
  have big := sizes.big
  have low := (Heat.packed big pos sizes.high sizes.limit).1
  have a : 2*n≤5*(n/2) := by omega
  have v := Nat.mul_le_mul a a
  rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm 5] at v
  rw [←Nat.mul_assoc,Nat.mul_comm r 4,Nat.mul_assoc]
  have zz := Nat.zero_le (r*s)
  omega

def exceptions (U : List (Normal n)) (r : Nat) :=
  U.filter (fun x => @decide (¬Slow x r) (Classical.propDecidable _))

theorem typical (large : 128≤L) (lower : 2^L≤n) (upper : n<2^(L+1)) :
    let r := groups n L
    let s := options n L
    let W := Heat.members n r (4*s)
    Distinct W ∧ W.length=(4*s)^r ∧
    (exceptions W r).length*4^r<W.length ∧
    ∀ x∈W, Filled n x ∧ Bottom.ready x ∧ score n x=2*r ∧
      (∀ i, weight (rowGoal n) x i≤1) ∧
      (∀ y, RealEdge n x y → score n y=score n x+1) ∧
      (∀ k, Walk (RealEdge n) x k (rowGoal n) → 4*r+2*(n/2-1)≤k) ∧
      ∃ k, k≤2816*n*r ∧ Walk (RealEdge n) x k (rowGoal n) := by
  let r := groups n L
  let s := options n L
  let W := Heat.members n r (4*s)
  have sizes := Heat.bounds large lower
  have room := room4 sizes (by omega)
  have pos : 0<4*s := Nat.mul_pos (by decide) sizes.base
  obtain ⟨d,len,boards⟩ := Heat.listed sizes.big room pos sizes.even
  have mem (x) : x∈exceptions W r ↔ x∈W ∧ ¬Slow x r :=
    member (V:=W) (p:=fun x => ¬Slow x r)
  have loss : (exceptions W r).length<s^r := by
    refine small_bad large lower upper sizes
      (precise W (fun x => ¬Slow x r) d) ?_ (fun x m => ((mem x).mp m).2)
    intro x m
    obtain ⟨a,b,c,_⟩ := boards x ((mem x).mp m).1
    exact ⟨a,b,c⟩
  refine ⟨d,len,?_,?_⟩
  · simp only [len,Nat.mul_pow]
    rw [Nat.mul_comm]
    exact Nat.mul_lt_mul_of_pos_left loss (Nat.pow_pos (by decide))
  intro x m
  obtain ⟨ok,h,v,a⟩ := boards x m
  refine ⟨ok,h,v,?_,fun _ e => Heat.strict sizes.big h e,?_,a⟩
  · obtain ⟨u,_,rfl⟩ := List.mem_map.mp m
    exact fun i => Heat.near n _ (Mark.choice_small pos u.val) ((rowGoal n).1 i)
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp m
  exact fun _ p => Heat.distance sizes.big room (Mark.choice_small pos u.val)
    sizes.positive ok p

#print axioms small_bad
#print axioms typical

end
end Geo.Basin.Temp

