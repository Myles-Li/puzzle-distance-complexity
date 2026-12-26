-- SPDX-License-Identifier: MIT

-- 高接受率用反向概率求和，低接受率用首次穿过下半盘的所有状态求和。
import TempMove
import HeatSlice
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin.Temp
open Heat
set_option maxHeartbeats 1200000
noncomputable section
open Classical
variable {n L t a b r : Nat} {V U : List (Normal n)} {x y : Normal n}

theorem hot_event (h : FullSet V) (big : 5≤n) (pa : 0<a) (b t : Nat)
    (uniq : Distinct U) (inc : ∀ x∈U, x∈V) (e : ∀ x∈U, score n x=2*r) :
    sum U (fun x => wins V t x a b)*a^(2*r) ≤ (t+1)*(4*(a+b))^t*(a+b)^(2*r) := by
  apply goal_bound (row h a b) (rowGoal n) t inc
  intro i
  have mg := Heat.goal_in h big
  calc
    _ = sum U (fun x => atTime V (Heat.jump V a b) i x (rowGoal n)*a^(2*r)) :=
      (sum_mul _ _ _).symm
    _ = sum U (fun x => atTime V (Heat.jump V a b) i (rowGoal n) x*(a+b)^(2*r)) :=
      same_sum (fun x m => to_goal h pa b i (inc x m) mg (e x m))
    _ = _ := sum_mul _ _ _
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_trans (sub uniq h.1 inc _)
        (Nat.le_of_eq (total_mass h.1 (row h a b) i mg)))

theorem cold_event (h : FullSet V) (mx : x∈V) (hx : Bottom.ready x)
    (scorepos : 0<score n x) (den : 0<a+b) (large : 128≤L)
    (lower : 2^L≤n) (upper : n<2^(L+1))
    (chill : a*a*(2^26*n)≤(a+b)*(a+b)*L) (t : Nat) :
    wins V t x a b*2^(n*L/16)≤(t+1)*(4*(a+b))^t := by
  let Y := V.filter (fun y => decide (Heat.C x y))
  have mem (y) : y∈Y ↔ y∈V ∧ Heat.C x y := member (V:=V) (p:=Heat.C x)
  have onC (y) (m : y∈Y) : Heat.C x y := ((mem y).mp m).2
  have each (i) : sum Y (atTime V (Heat.jump V a b) i x)*2^(n*L/16) ≤ (4*(a+b))^i :=
    Heat.cold_sum (f:=atTime V (Heat.jump V a b) i x) ((h.2 x).mp mx) den chill
      large lower upper (precise V (Heat.C x) h.1) onC
      (fun y m => uphill h den i mx ((mem y).mp m).1 (onC y m).2.2.2)
  apply Nat.le_trans _ (visit_bound Y t each)
  apply Nat.mul_le_mul_right
  refine crossing (row h a b) Y (Bottom.Held x)
    (fun _ _ held _ => Heat.held_ne_score hx scorepos held) ?_ t mx
    (Bottom.seed ((h.2 x).mp mx))
  intro y my held miss z mz p
  rcases Heat.positive h my mz p with eq|edge
  · exact eq ▸ held
  exact Bottom.step held
    (fun past => miss ((mem y).mpr ⟨my,Bottom.crossing hx held past⟩)) edge

#print axioms hot_event
#print axioms cold_event

end
end Geo.Basin.Temp

