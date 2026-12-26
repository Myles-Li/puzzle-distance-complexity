-- SPDX-License-Identifier: MIT

-- 低温阶段，在杀死越界路径前，传播的分布仅支持下半盘内的布置。
import RisePlan
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin.Temp.Rise
open Heat
set_option maxHeartbeats 1200000
noncomputable section
open Classical
variable {n L t a b r i j d B I : Nat} {V U : List (Normal n)} {x y : Normal n}
variable {A : Program B} {E s : Nat}

theorem held (h : FullSet V) (ok : Filled n x) (home : Bottom.ready x)
    (chill : A.a i<j) (my : y∈V)
    (p : 0<share V A j i x y) : Bottom.Held x y := by
  induction i generalizing y with
  | zero =>
    by_cases e : x=y
    · exact e ▸ Bottom.seed ok
    simp only [share,live,u_zero e] at p
    omega
  | succ i ih =>
    have cold : A.a i<j := Nat.lt_of_le_of_lt (A.inc i) chill
    rw [share,live] at p
    obtain ⟨z,m,q⟩ := found p
    by_cases e : stop A j i x z
    · rw [safe,if_pos e,Nat.zero_mul] at q; omega
    rw [safe,if_neg e] at q
    have prev := ih cold m (Nat.pos_of_mul_pos_right q)
    have step : 0<Heat.jump V (A.a (i+1)) (B-A.a (i+1)) z y := Nat.pos_of_mul_pos_left q
    rcases Heat.positive h m my step with eq|edge
    · exact eq ▸ prev
    exact Bottom.step prev
      (fun past => e (.inr ⟨cold,Bottom.crossing home prev past⟩)) edge

theorem above (h : FullSet V) (starts : Starts n E U)
    (chill : A.a i<j) (my : y∈V) (p : 0<whole V U A j i y) : E≤score n y := by
  obtain ⟨x,m,q⟩ := found p
  have v := Bottom.score_change (starts.home x m)
    (held h (starts.good x m) (starts.home x m) chill my q)
  rw [starts.score_eq x m] at v
  omega

theorem initial (starts : Starts n E U) (V : List (Normal n)) (A : Program B) (j : Nat) :
    Cap E B (A.a 0) (min (A.a 0) j) 0 (whole V U A j 0) V := by
  intro y _
  have e : whole V U A j 0 y = sum U (unit y) :=
    same_sum (fun x _ => u_symm x y)
  rw [e]
  by_cases m : y∈U
  · rw [single starts.uniq m,Nat.pow_zero,Nat.one_mul,Nat.one_mul,
        starts.score_eq _ m,Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.min_le_left _ _) _)
  have zero : sum U (unit y)=0 := blank_sum (fun x mx =>
    u_zero (fun eq => m (eq.symm ▸ mx)))
  simp [zero]

theorem dominate (h : FullSet V) (starts : Starts n E U)
    (A : Program B) (j i : Nat) :
    Cap E B (A.a i) (min (A.a i) j) i (whole V U A j i) V := by
  induction i with
  | zero => exact initial starts V A j
  | succ i ih =>
    apply advance h (A.pos _) (A.valid _) _ (fun y _ => next V U A j i y)
    have inc := A.inc i
    by_cases cold : A.a i<j
    · rw [Nat.min_eq_left (Nat.le_of_lt cold)] at ih
      let c := min (A.a (i+1)) j
      have rise : A.a i≤c := by dsimp [c]; omega
      have slide := update ih rise (A.pos _) (fun _ m => above h starts cold m)
      exact relax slide (Nat.min_le_left _ _)
    rw [Nat.min_eq_right (Nat.le_of_not_gt cold)] at ih
    rw [Nat.min_eq_right (show j≤A.a (i+1) by omega)]
    exact relax ih inc

#print axioms held
#print axioms dominate

end
end Geo.Basin.Temp.Rise

