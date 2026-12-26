/- SPDX-License-Identifier: MIT
   反向、反射及逐轴下界。-/
import Projection
open ClearRows OptimalSearch
namespace Parking
set_option maxHeartbeats 1800000
variable {T : Type} {n : Int} {s t u : Board T} {z w y : Pos}
variable {v v' h h' : Cost T} {a b : Nat}

theorem Path.rev (run : Path n s z t w v h a) (ok : Proper n s z) :
    Path n t w s z v h a := by
  induction run with
  | stay => exact .stay _ _
  | @step s z w _ adj =>
    have step := Path.step (s:=scatter s z w) (z:=w) ok.blank (by unfold Adj at *; omega)
    have undo : scatter (scatter s z w) w z=s := by
      funext i
      by_cases eq : s i=w <;> simp [scatter,eq,ok.apart i]
    have rev (axis : Bool) :
        price axis (scatter s z w) w z = price axis s z w := by
      have ve : vertical w z=vertical z w := by simp [vertical,ne_comm]
      unfold price
      rw [ve]
      have fee : toll (scatter s z w) z=toll s w := by
        funext i
        by_cases eq : s i=w <;> simp [scatter,toll,eq,ok.apart i]
      rw [fee]
    rwa [undo,rev,rev] at step
  | @join s t u z x y v h v' h' a b p _ ih jh =>
    have full := (jh (preserve p ok)).join (ih ok)
    have pc (f g : Cost T) : plus g f = plus f g := by funext i; simp [plus,Nat.add_comm]
    rwa [pc v,pc h,Nat.add_comm] at full

theorem lower (run : Path n s z t w v h a) (i : T) :
    ((s i).1-(t i).1).natAbs ≤ v i ∧ ((s i).2-(t i).2).natAbs ≤ h i := by
  induction run with
  | stay => simp
  | @step s z w _ adj =>
    by_cases eq : s i=w
    · by_cases hor : z.1=w.1
      · simp [price,scatter,vertical,eq,toll,hor,zero]
        unfold Adj at adj; omega
      · simp [price,scatter,vertical,eq,toll,hor,zero]
        unfold Adj at adj; omega
    · simp [scatter,eq]
  | join _ _ ih jh => unfold plus; omega

def flipA (n : Int) (p : Bool) (x : Int) := if p then n+1-x else x
def turn (n : Int) (vr hr : Bool) (z : Pos) : Pos := (flipA n vr z.1, flipA n hr z.2)
def turned (n : Int) (vr hr : Bool) (s : Board T) : Board T := fun i => turn n vr hr (s i)

variable {vr hr : Bool}

@[simp] theorem twice (n : Int) (p : Bool) (x : Int) : flipA n p (flipA n p x)=x := by
  unfold flipA; cases p <;> simp <;> omega
@[simp] theorem turn_twice (n : Int) (v h : Bool) (z : Pos) : turn n v h (turn n v h z)=z := by
  simp [turn]
@[simp] theorem board_twice (n : Int) (v h : Bool) (s : Board T) :
    turned n v h (turned n v h s)=s := by funext i; simp [turned]

@[simp] theorem flip_eq {x y : Int} {p : Bool} :
    flipA n p x = flipA n p y ↔ x = y := by
  unfold flipA; cases p <;> simp <;> omega

@[simp] theorem turn_eq : turn n vr hr z = turn n vr hr w ↔ z=w :=
  ⟨fun e => by simpa using congrArg (turn n vr hr) e, fun e => by rw [e]⟩

theorem turn_ok (ok : InBoard n z) : InBoard n (turn n vr hr z) := by
  unfold InBoard at *
  simp only [turn,flipA]
  cases vr <;> cases hr <;> simp <;> omega

theorem turn_ad (adj : Adj z w) : Adj (turn n vr hr z) (turn n vr hr w) := by
  unfold Adj at *
  simp only [turn,flipA]
  cases vr <;> cases hr <;> simp <;> omega

theorem proper_turn (ok : Proper n s z) (vr hr : Bool) :
    Proper n (turned n vr hr s) (turn n vr hr z) :=
  ⟨turn_ok ok.blank,fun i => turn_ok (ok.labeled i),
   fun i e => ok.apart i (turn_eq.mp e),fun i j e => ok.unique i j (turn_eq.mp e)⟩

theorem Path.flip (run : Path n s z t w v h a) (vr hr : Bool) :
    Path n (turned n vr hr s) (turn n vr hr z) (turned n vr hr t) (turn n vr hr w) v h a := by
  induction run with
  | stay => exact .stay _ _
  | join _ _ ih jh => exact ih.join jh
  | @step s z w valid adj =>
    have step := Path.step (s:=turned n vr hr s) (turn_ok (vr:=vr) (hr:=hr) valid) (turn_ad adj)
    have eq : scatter (turned n vr hr s) (turn n vr hr z) (turn n vr hr w) =
        turned n vr hr (scatter s z w) := by
      funext i; by_cases he : s i=w <;> simp [turned,scatter,he]
    have pr (axis : Bool) : price axis (turned n vr hr s) (turn n vr hr z) (turn n vr hr w) =
        price axis s z w := by
      have fee : toll (turned n vr hr s) (turn n vr hr w)=toll s w := by
        funext i; simp [turned,toll]
      have ve : vertical (turn n vr hr z) (turn n vr hr w)=vertical z w := by
        simp [vertical,turn]
      unfold price
      rw [ve,fee]
    rwa [eq,pr,pr] at step

#print axioms Path.rev
#print axioms Path.flip
#print axioms lower
end Parking
