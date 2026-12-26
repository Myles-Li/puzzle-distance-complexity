-- SPDX-License-Identifier: MIT

-- 可以先看盘面，再从很大的预定升温表清单中挑一条。
-- 一条表可以有任意多次升温。用一次有限并集界控制所有表。
import RisePrecision
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin.Temp.Rise
open Heat
set_option maxHeartbeats 1200000
noncomputable section
open Classical
variable {n L t a b r i j d B I : Nat} {V U : List (Normal n)} {x y : Normal n}
variable {A : Program B} {E s : Nat}
variable {p : Ramp} {k : Nat}

def count {α : Type} (l : List α) (P : α → Prop) :=
  sum l (fun z => if P z then 1 else 0)

theorem count_eq {α : Type} (l : List α) (P : α → Prop) :
    count l P=(l.filter (fun z => decide (P z))).length := by
  rw [count,←Nat.mul_one (List.length _),←sum_const]
  exact only l (fun _ => 1) P

theorem union {α β : Type} (l : List α) (m : List β) (P : α → β → Prop)
    (each : ∀ x∈l, count m (P x)≤s) :
    count m (fun y => ∃ x∈l, P x y)≤l.length*s := by
  have add : sum l (fun x => count m (P x))≤l.length*s := by
    rw [←sum_const]
    exact sum_le each
  refine Nat.le_trans ?_ add
  unfold count
  rw [sum_swap l]
  apply sum_le
  intro y _
  split
  · rename_i hx
    obtain ⟨x,h,px⟩ := hx
    have z := sum_above h (fun x => if P x y then 1 else 0)
    rw [if_pos px] at z
    exact z
  exact Nat.zero_le _

theorem one_ramp (h : FullSet V) (st : Starts n (2*r) U)
    (wide : 128≤L) (lo : 2^L≤n) (hi : n<2^(L+1))
    (sizes : Heat.Bounds n L r s) (p : Ramp) :
    count U (Soon V p r)<s^r := by
  rw [count_eq]
  let W := U.filter (fun x => decide (Soon V p r x))
  have mem (x) : x∈W ↔ x∈U ∧ Soon V p r x := member (V:=U) (p:=Soon V p r)
  have est : Starts n (2*r) W :=
    ⟨st.nonzero,precise U (Soon V p r) st.uniq,
      fun x m => st.good x ((mem x).mp m).1,fun x m => st.home x ((mem x).mp m).1,
      fun x m => st.score_eq x ((mem x).mp m).1⟩
  obtain ⟨k,hk⟩ := same_bits (U:=W) (fun x m => ((mem x).mp m).2)
  exact small h est wide lo hi sizes (light p k) hk

theorem all_ramps (h : FullSet V) (wide : 128≤L) (lo : 2^L≤n) (hi : n<2^(L+1))
    (menu : List Ramp) :
    let r := groups n L
    let s := options n L
    let W := Heat.members n r (4*s)
    count W (fun x => ∃ p∈menu, Soon V p r x)*4^r ≤ menu.length*W.length := by
  let r := groups n L
  let s := options n L
  let W := Heat.members n r (4*s)
  obtain ⟨d,len,_,facts⟩ := typical wide lo hi
  have bounds := Heat.bounds wide lo
  have st : Starts n (2*r) W :=
    ⟨Nat.mul_pos (by decide) bounds.positive,d,fun x m => (facts x m).1,
      fun x m => (facts x m).2.1,fun x m => (facts x m).2.2.1⟩
  have le := union menu W (fun p => Soon V p r)
    (fun p _ => Nat.le_of_lt (one_ramp h st wide lo hi bounds p))
  apply Nat.le_trans (Nat.mul_le_mul_right (4^r) le)
  rw [len,Nat.mul_pow, Nat.mul_assoc,Nat.mul_comm (s^r)]
  exact Nat.le_refl _

theorem guarantee (h : FullSet V) (m : x∈V) (safe : ¬Soon V p r x) (k : Nat) :
    let t := ticks r
    2^r*(2^k*high V p t k x) ≤ (2^k+2^r*t)*Temp.mass t k := by
  let t := ticks r
  have v : 2^r*low V p t k x≤Temp.mass t k := by
    rw [Nat.mul_comm]
    exact Nat.le_of_not_gt (fun z => safe ⟨k,z⟩)
  calc
    _ ≤ 2^r*(2^k*low V p t k x+t*Temp.mass t k) :=
      Nat.mul_le_mul_left _ (narrow h m p t k)
    _ = 2^k*(2^r*low V p t k x)+(2^r*t)*Temp.mass t k := by rw [Nat.mul_add]; ac_rfl
    _ ≤ _ := by rw [Nat.add_mul]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ v) _

#print axioms one_ramp
#print axioms all_ramps
#print axioms guarantee

end
end Geo.Basin.Temp.Rise

