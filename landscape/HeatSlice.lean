/-
SPDX-License-Identifier: MIT
把低温下同一位移层的整数权重上界相加。每个边界盘取其相对起点的实际位移，
以共同分母逐层相消，避免把不同层的幂次混用。
-/
import HeatSliceSpace
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin.Heat
set_option maxHeartbeats 1400000
variable {n A B L mass h k j : Nat} {x y : Normal n} {ys : List (Normal n)}
  {f : Normal n → Nat}

theorem slice_sum (ox : Filled n x) (pos : 0<B)
    (cold : A*A*(2^26*n)≤B*B*L) (large : 128≤L)
    (lower : 2^L≤n) (upper : n<2^(L+1))
    (clean : Distinct ys)
    (inside : ∀ y∈ys, C x y ∧ displacement n x y=h)
    (point : ∀ y∈ys, f y*B^h≤mass*A^h) :
    sum ys f * ((2*n*n*n+1)*2^(n*L/16)) ≤ mass := by
  by_cases nonempty : ∃ y, y∈ys
  · obtain ⟨y,hy⟩ := nonempty
    have far : n/2-1≤h := (inside y hy).2 ▸ (inside y hy).1.2.2.1
    let scale := (2*n*n*n+1)*2^(n*L/16)
    have count := slice_bound (d:=n/2-1) (h:=h) ox (Front.get_unique clean)
      (fun v hv => ⟨(inside v hv).1.1,(inside v hv).2,(inside v hv).1.2.1⟩)
    have exact_cap := cold_slice large lower upper cold far
    have cap : scale*ys.length*A^h≤B^h :=
      Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left scale count)) exact_cap
    have charge : sum ys f * B^h≤ys.length*(mass*A^h) := by
      rw [←sum_mul,←sum_const ys (mass*A^h)]
      exact sum_le point
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=h) pos)
    calc
      B^h * (sum ys f * scale) = sum ys f * B^h * scale := by ac_rfl
      _ ≤ ys.length*(mass*A^h)*scale := Nat.mul_le_mul_right _ charge
      _ = mass*(scale*ys.length*A^h) := by ac_rfl
      _ ≤ mass*B^h := Nat.mul_le_mul_left mass cap
      _ = B^h*mass := Nat.mul_comm _ _
  cases ys with
  | nil => simp [sum]
  | cons y ys => exact False.elim (nonempty ⟨y,by simp⟩)

theorem sum_by_pred {X : Type} (l : List X) (p : X → Bool) (f : X → Nat) :
    sum l (fun x => if p x then f x else 0)=sum (l.filter p) f := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [sum,ih,List.filter_cons]
    split <;> simp [sum]

theorem cold_sum (ox : Filled n x) (pos : 0<B)
    (cold : A*A*(2^26*n)≤B*B*L) (large : 128≤L)
    (lower : 2^L≤n) (upper : n<2^(L+1))
    (clean : Distinct ys) (onC : ∀ y∈ys, C x y)
    (point : ∀ y∈ys, f y * B^(displacement n x y) ≤ mass * A^(displacement n x y)) :
    sum ys f *2^(n*L/16)≤mass := by
  let t := 2*n*n*n
  let scale := (t+1)*2^(n*L/16)
  let test := fun h y => decide (displacement n x y=h)
  let g := fun y h => if test h y then f y else 0
  have enough : sum ys f ≤ sum (terms t) (fun h => sum ys (fun y => g y h)) := by
    rw [←sum_swap ys (terms t) g]
    apply sum_le
    intro y hy
    have cap : displacement n x y∈terms t :=
      term_mem.mpr (displacement_cap ox (onC _ hy).1)
    have a := sum_above cap (g y)
    simpa only [g,test,decide_eq_true_eq,ite_true] using a
  have slice (h : Nat) : sum ys (fun y => g y h) * scale≤mass := by
    change sum ys (fun y => if test h y then f y else 0) * scale≤mass
    rw [sum_by_pred]
    apply slice_sum (h:=h) ox pos cold large lower upper (Ink.fresh_filter _ clean)
    · intro y hy
      obtain ⟨m,e⟩ := List.mem_filter.mp hy
      exact ⟨onC _ m,of_decide_eq_true e⟩
    intro y hy
    obtain ⟨m,e⟩ := List.mem_filter.mp hy
    rw [←(show displacement n x y=h from of_decide_eq_true e)]
    exact point y m
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos t)
  calc
    (t+1)*(sum ys f * 2^(n*L/16)) = sum ys f * scale := by dsimp only [scale];ac_rfl
    _ ≤ sum (terms t) (fun h => sum ys (fun y => g y h))*scale :=
      Nat.mul_le_mul_right _ enough
    _ = sum (terms t) (fun h => sum ys (fun y => g y h)*scale) := (sum_mul _ _ _).symm
    _ ≤ sum (terms t) (fun _ => mass) := sum_le (fun h _ => slice h)
    _ = (t+1)*mass := by rw [sum_const,term_len]

#print axioms slice_sum
#print axioms cold_sum
end Geo.Basin.Heat

