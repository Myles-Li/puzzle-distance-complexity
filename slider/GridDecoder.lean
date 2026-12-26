-- SPDX-License-Identifier: MIT
import GridCheckRows

/-!
半径 R 的各开球互不相交。若查询落入某个开球，只有这个中心
可能受隐藏目标影响。若查询在所有开球外，费用恒为截断值 R。
-/
namespace Grid.Dense
open PuzzleLogic SwitchCost
variable {m : Nat}

abbrev Point (m : Nat) := Bits (length m)

def find (w : Point m) : List (Bits m) → Bits m
  | [] => zeros m
  | x::xs => if distance w (code x) < radius m then x else find w xs

def decode (w : Point m) := find w (words m)

theorem distinct (x y : Bits m) (w : Point m)
    (left : distance w (code x) ≤ radius m) (right : distance w (code y) ≤ radius m) :
    x=y := by
  apply Classical.byContradiction
  intro ne
  have gap := separated ne
  have h := Valley.triangle (code x) w (code y)
  rw [Valley.commute (code x) w] at h
  omega

theorem decode_ok {x : Bits m} {w : Point m} (near : distance w (code x) < radius m) :
    decode w = x := by
  have localize (xs : List (Bits m)) (hit : x ∈ xs) : find w xs = x := by
    induction xs with
    | nil => contradiction
    | cons y ys ih =>
      rw [find]
      split
      · next here => exact distinct y x w (Nat.le_of_lt here) (Nat.le_of_lt near)
      next absent =>
        rcases List.mem_cons.mp hit with rfl|mem
        · contradiction
        exact ih mem
  exact localize _ (((words_list m).2 _).mpr trivial)

theorem large (pos : 0<m) : 2 ≤ radius m := by unfold radius; omega

theorem origin (x : Bits m) (pos : 0<m) : decode (code x) = x :=
  decode_ok (by rw [ham_refl]; have := large pos; omega)

theorem injective (x y : Bits m) (e : code x = code y) : x=y := by
  apply Classical.byContradiction
  intro neq
  have gap := separated neq
  rw [e,ham_refl] at gap
  contradiction

def value (t : Bits m) (w : Point m) :=
  min (radius m) (distance w (code (decode w)) + Valley.penalty t (decode w))

theorem cap (t : Bits m) (w : Point m) : value t w ≤ radius m := Nat.min_le_left _ _

theorem via (t x : Bits m) (w : Point m) :
    value t w ≤ distance w (code x) + Valley.penalty t x := by
  by_cases near : distance w (code x) < radius m
  · rw [value,decode_ok near]
    exact Nat.min_le_right _ _
  have := cap t w
  omega

theorem local_value (t x : Bits m) (w : Point m) (near : distance w (code x) < radius m) :
    value t w = distance w (code x) + Valley.penalty t x := by
  rw [value,decode_ok near]
  exact Nat.min_eq_right (by unfold Valley.penalty; split <;> omega)

theorem global_min (pos : 0<m) (t : Bits m) (w : Point m) :
    value t w = 0 ↔ w = code t := by
  constructor
  · intro cheap
    have r := large pos
    have eq : distance w (code (decode w)) + Valley.penalty t (decode w) = 0 := by
      unfold value at cheap
      omega
    have sure : decode w = t := by
      apply Classical.byContradiction
      intro bad
      rw [Valley.paid bad] at eq
      omega
    rw [sure] at eq
    exact ham_zero.mp (by omega)
  rintro rfl
  have := via t t (code t)
  rw [ham_refl,Valley.free] at this
  omega

#print axioms decode_ok
#print axioms injective
#print axioms local_value
#print axioms global_min

theorem split (w v : Point m) (t s : Bits m) (j : Nat) (fit : j ≤ radius m) :
    distance (key t w) (full v s (unary (radius m) j)) =
      distance w v + (distance t s+j) := by
  rw [key,full,full,distance_cat,distance_cat,ham_unary fit]

theorem lower (pos : 0<m) (t : Bits m) (w : Point m) (z : Bits (width m)) (x : Bits m)
    (good : Holds (script m) z x) : value t w ≤ distance (key t w) z := by
  obtain ⟨v,s,u,rfl⟩ := decompose z
  have wide := large pos
  rcases (holds _ _ _ _).mp good with rfl|⟨rfl,rfl|⟨rfl,rfl⟩⟩
  · rw [split _ _ _ _ _ (Nat.le_refl _)]
    have := cap t w
    omega
  · rw [split _ _ _ _ _ (by omega)]
    have a := via t x w
    unfold Valley.penalty at a
    split at a <;> omega
  rw [split _ _ _ _ _ (by omega)]
  have a := via t s w
  by_cases same : s=t
  · subst s
    rw [Valley.free] at a
    omega
  have d : distance t s ≠ 0 := fun eq => same (ham_zero.mp eq).symm
  rw [Valley.paid same] at a
  omega

theorem charge (pos : 0<m) (t : Bits m) (w : Point m) :
    Nearest (Holds (script m)) (key t w) (value t w) := by
  refine ⟨?_,lower pos t w⟩
  by_cases top : value t w = radius m
  · refine ⟨full w t (unary _ (radius m)),t,(holds _ _ _ _).mpr (.inl rfl),?_⟩
    rw [split _ _ _ _ _ (Nat.le_refl _),ham_refl,ham_refl,top]
    omega
  have wide := large pos
  have eq : value t w = distance w (code (decode w)) + Valley.penalty t (decode w) := by
    unfold value at *
    omega
  by_cases e : decode w=t
  · refine ⟨full (code t) t (unary _ 0),t,(holds _ _ _ _).mpr (.inr ⟨rfl,.inr ⟨rfl,rfl⟩⟩),?_⟩
    rw [split _ _ _ _ _ (by omega),ham_refl,eq,e,Valley.free]
  refine ⟨full (code (decode w)) t (unary _ 1),decode w,
    (holds _ _ _ _).mpr (.inr ⟨rfl,.inl rfl⟩),?_⟩
  rw [split _ _ _ _ _ (by omega),ham_refl,eq,Valley.paid e]

#print axioms lower
#print axioms charge

end Grid.Dense
