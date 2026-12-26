-- SPDX-License-Identifier: MIT

-- 只要同分初态不少于 s^r，冷、热两段在每一拍的总截获份额都至多 4^(-r)。
import RiseBill
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin.Temp.Rise
open Heat
set_option maxHeartbeats 1200000
noncomputable section
open Classical
variable {n L t a b r i j d B I : Nat} {V U : List (Normal n)} {x y : Normal n}
variable {A : Program B} {E s : Nat}

theorem scale_hot (p : 0<j) (enough : 4*(B*B)≤s*(j*j))
    (many : s^r≤U.length) {v w : Nat} (bound : v*j^(2*r)≤w*B^(2*r)) :
    v*4^r≤U.length*w := by
  apply right_cut _ (show 0<j^(2*r) from Nat.pow_pos p)
  calc
    _ = (v*j^(2*r))*4^r := by ac_rfl
    _ ≤ w*B^(2*r)*4^r := Nat.mul_le_mul_right _ bound
    _ = w*(4*(B*B))^r := by rw [Nat.pow_mul B,Nat.pow_two, Nat.mul_pow 4]; ac_rfl
    _ ≤ w*(s*(j*j))^r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left enough _)
    _ = s^r*w*j^(2*r) := by rw [Nat.mul_pow s,Nat.pow_mul j,Nat.pow_two]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ many)

theorem due_bound (h : FullSet V) (st : Starts n (2*r) U)
    (wide : 128≤L) (lo : 2^L≤n) (hi : n<2^(L+1))
    (sizes : Heat.Bounds n L r s) (many : s^r≤U.length)
    (cut : Cut n L B j) (A : Program B) (i : Nat) :
    due V U A j i * 4^r≤U.length*(4*B)^i := by
  rcases Nat.lt_or_ge (A.a i) j with chill|warm
  · apply Nat.le_trans _ (chill_budget h st wide lo hi cut chill)
    apply Nat.mul_le_mul_left
    have c := sizes.high
    rw [show 4=2^2 by decide,←Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact scale_hot cut.pos (Heat.hot_scale (by omega) sizes.enough cut.large)
    many (hot_budget h sizes.big st warm)

theorem average (h : FullSet V) (st : Starts n (2*r) U)
    (wide : 128≤L) (lo : 2^L≤n) (hi : n<2^(L+1))
    (sizes : Heat.Bounds n L r s) (many : s^r≤U.length)
    (A : Program B) (t : Nat) :
    sum U (success V A t) * 4^r ≤ (t+1)*(U.length*(4*B)^t) := by
  have pb := Nat.lt_of_lt_of_le (A.pos 0) (A.valid 0)
  have big := sizes.big
  obtain ⟨j,cut⟩ := threshold n L B (by omega) (by omega) pb
  apply Nat.le_trans _ (bill (U:=U) (V:=V) (T:=mat V A) (G:=stop A j) (B:=4*B)
    (fun i => due_bound h st wide lo hi sizes many cut A i) t)
  apply Nat.mul_le_mul_right
  apply sum_le
  intro x mx
  exact more_paid (T:=mat V A) (G:=target n) (H:=stop A j) h.1 (total h A)
    (fun _ _ _ e => .inl e) t ((h.2 x).2 (st.good x mx))

theorem sum_strict {α : Type} {f : α → Nat} {l : List α} {m : Nat}
    (ne : l≠[]) (least : ∀ x∈l, m<f x) : l.length*m<sum l f := by
  cases l with
  | nil => contradiction
  | cons x l =>
    have h : l.length*m≤sum l f := by
      rw [←sum_const]
      exact sum_le (fun y my => Nat.le_of_lt (least y (List.mem_cons.mpr (.inr my))))
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,sum]
    exact Nat.add_lt_add_of_lt_of_le (least _ (List.mem_cons.mpr (.inl rfl))) h

def fast (V : List (Normal n)) (A : Program B) (r : Nat) (x : Normal n) :=
  (4*B)^(ticks r)<success V A (ticks r) x*2^r

theorem small (h : FullSet V) (st : Starts n (2*r) U)
    (wide : 128≤L) (lo : 2^L≤n) (hi : n<2^(L+1))
    (sizes : Heat.Bounds n L r s) (A : Program B)
    (quick : ∀ x∈U, fast V A r x) : U.length<s^r := by
  apply Nat.lt_of_not_le
  intro many
  have ne : U≠[] := by
    have p : 0<s^r := Nat.pow_pos sizes.base
    intro nil
    rw [nil,List.length_nil] at many
    omega
  let t := ticks r
  have le := average h st wide lo hi sizes many A t
  have top : t+1≤2^r := Nat.le_trans (Nat.le_of_eq (Heat.width r))
    (Nat.pow_le_pow_right (by decide) (by omega))
  have bound : sum U (success V A t) * 2^r ≤ U.length*(4*B)^t := by
    apply right_cut _ (show 0<2^r from Nat.pow_pos (by decide))
    rw [Nat.mul_assoc _ (2^r),←Nat.mul_pow,show 2*2=4 by decide]
    exact Nat.le_trans le (by rw [Nat.mul_comm _ (2^r)]; exact Nat.mul_le_mul_right _ top)
  have b := sum_strict (f:=fun x => success V A t x*2^r) (m:=(4*B)^t) ne quick
  rw [sum_mul] at b
  exact Nat.not_lt_of_ge bound b

#print axioms average
#print axioms small

end
end Geo.Basin.Temp.Rise

