-- SPDX-License-Identifier: MIT
import GridTransmit

/-!
保留同一套奇偶行，改用稍紧的整数不等式，中心距离严格大于 6m。
每次允许一次取得周围半径 m+1 内所有补全的精确费用，
仍至多有一个隐藏目标能使这份局部表偏离公开基线。
-/
namespace Grid.Dense
open PuzzleLogic SwitchCost
variable {m : Nat}

theorem numeric_wide (m : Nat) (pos : 0<m) :
    3^(18*m)*(2^m*2^m) < 2^(18*m)*2^(13*m) := by
  rw [Nat.pow_mul,Nat.pow_mul,Nat.pow_mul,←Nat.mul_pow,←Nat.mul_pow,←Nat.mul_pow]
  exact strict_power (by decide) pos

theorem wide_gap (pos : 0<m) {x y : Bits m} (ne : x ≠ y) :
    6*m < distance (code x) (code y) := by
  have cap := Nat.lt_of_le_of_lt (energy_bound m (18*m)) (numeric_wide m pos)
  exact spread (basis m) (Nat.lt_of_mul_lt_mul_left cap) ne

namespace Window

def size (m : Nat) := m+1
def reach (m : Nat) := radius m + m

theorem one (pos : 0<m) (x y : Bits m) (w : Point m)
    (l : distance w (code x) ≤ reach m) (r : distance w (code y) ≤ reach m) : x=y := by
  apply Classical.byContradiction
  intro ne
  have gap := wide_gap pos ne
  have h := Valley.triangle (code x) w (code y)
  rw [Valley.commute (code x) w] at h
  unfold reach radius at l r
  omega

def locate (w : Point m) : List (Bits m) → Bits m
  | [] => zeros m
  | x::xs => if distance w (code x) ≤ reach m then x else locate w xs

def center (w : Point m) := locate w (words m)

theorem center_eq (pos : 0<m) {w : Point m} {t : Bits m} (hit : distance w (code t) ≤ reach m) :
    center w = t := by
  have good (xs : List (Bits m)) (mem : t ∈ xs) : locate w xs = t := by
    induction xs with
    | nil => contradiction
    | cons x xs ih =>
      rw [locate]
      split
      · next here => exact one pos x t w here hit
      next outside =>
        rcases List.mem_cons.mp mem with rfl|later
        · contradiction
        exact ih later
  exact good _ (((words_list m).2 _).mpr trivial)

theorem public (pos : 0<m) {w u : Point m} {t : Bits m} (wrong : center w ≠ t)
    (inside : distance w u ≤ size m) : value t u = baseline u := by
  have away : radius m ≤ distance u (code t) := by
    apply Nat.le_of_not_lt
    intro near
    have tri := Valley.triangle w u (code t)
    apply wrong
    apply center_eq pos
    unfold reach
    unfold size at inside
    omega
  have e := exception t u
  rw [if_neg (Nat.not_lt.mpr away),Nat.add_zero] at e
  exact e

abbrev Profile (m : Nat) := Point m → Nat

def profile (K : Nat) (t : Bits m) (w : Point m) : Profile m :=
  fun u => if distance w u ≤ size m then answer K t u else 0

def response (K : Nat) (w : Point m) (z : Nat) : Profile m :=
  fun u => if distance w u ≤ size m then
    (if z = 0 then answer K (center w) u else K+2*baseline u) else 0

theorem response_eq (pos : 0<m) (K : Nat) (w : Point m) (t : Bits m) :
    response K w (Valley.answer 0 t (Valley.copies (center w))) = profile K t w := by
  funext u
  unfold response profile
  by_cases hit : center w = t
  · rw [hit,if_pos ((Valley.zero_cost _ _ _).mpr rfl)]
  rw [if_neg (show Valley.answer 0 t (Valley.copies (center w)) ≠ 0 from
    fun eq => hit (Valley.copies_one _ _ ((Valley.zero_cost _ _ _).mp eq)))]
  split
  · next step => rw [answer,public pos hit step]
  rfl

@[simp] theorem self (K : Nat) (t : Bits m) (w : Point m) : profile K t w w = answer K t w :=
  if_pos (by rw [ham_refl]; exact Nat.zero_le _)

#print axioms wide_gap
#print axioms center_eq
#print axioms public
#print axioms response_eq
end Window
end Grid.Dense
