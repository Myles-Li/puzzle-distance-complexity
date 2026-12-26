/- SPDX-License-Identifier: MIT
   任意方向通过坐标反射归约到标准的右下折线。-/
import SinglePark
open ClearRows OptimalSearch
namespace Parking
set_option maxHeartbeats 1800000
variable {T : Type} {n : Int} {s t u : Board T} {z w y : Pos}
variable {v v' h h' : Cost T} {a b : Nat}

variable {k q p side u : Int} {i : T} [DecidableEq T]

@[simp] theorem abs_flip (f : Bool) (n x y : Int) :
    (flipA n f x-flipA n f y).natAbs = (x-y).natAbs := by
  cases f <;> simp [flipA] <;> omega

theorem Front.reflect (fr : Front n k q s i p side) (vr hr : Bool) :
    Front n (flipA n vr k) (flipA n hr q) (turned n vr hr s) i
      (flipA n hr p) (flipA n hr side) := by
  constructor
  · have := fr.park; cases hr <;> simp [flipA] <;> omega
  · simpa only [turned,turn,abs_flip] using fr.distant
  · intro j; simpa [turned,turn] using fr.lane j
  · have := fr.beside; cases hr <;> simp [turned,turn,flipA] <;> omega
  · intro j e
    apply fr.avoid j
    exact turn_eq (n:=n) (vr:=vr) (hr:=hr) |>.mp e
  · intro j; simpa [turned,turn] using fr.depth j
  · intro j e
    have old : (s j).1=k := flip_eq.mp e
    have diff := fr.spacing j old
    cases hr <;> simp [turned,turn,flipA] <;> omega

theorem park_one (ok : Proper n s (u,q)) (fr : Front n k q s i p side)
    (center : 1≤k ∧ k≤n) :
    ∃ d : Nat, (d:Int)≤15*n ∧ Path n s (u,q) (put s i (k,p)) (u,q)
        (billOne i ((s i).1-k).natAbs) (billOne i ((s i).2-p).natAbs) d := by
  let vr : Bool := decide (k<(s i).1)
  let hr : Bool := decide (p<(s i).2)
  have above : flipA n vr (s i).1 < flipA n vr k := by
    have := fr.distant; simp [flipA,vr]; split <;> omega
  have right : flipA n hr (s i).2 ≤ flipA n hr p := by
    simp [flipA,hr]; split <;> omega
  have center' : flipA n vr k≤n := by unfold flipA; split <;> omega
  obtain ⟨d,bound,run⟩ := park_right (proper_turn ok vr hr) (fr.reflect vr hr) rfl
    above right center'
  have path := run.flip vr hr
  have flipPut : turned n vr hr (put (turned n vr hr s) i (turn n vr hr (k,p))) =
      put s i (k,p) := by
    funext j
    by_cases eq : j=i
    · subst j; simp [turned]
    · simp [turned,put,eq]
  change turned n vr hr (put (turned n vr hr s) i (flipA n vr k,flipA n hr p)) =
      put s i (k,p) at flipPut
  rw [flipPut,board_twice,abs_flip,abs_flip] at path
  simp only [turn,twice] at path
  exact ⟨d,bound,path⟩

#print axioms park_one
end Parking
