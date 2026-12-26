-- SPDX-License-Identifier: MIT
-- 路径从距离零上升至 d 再回到零，按时刻累加的角距至少 d²。
import TileDistance
namespace TileNet.Separation
open Physical TileCharge PuzzleLogic
variable {n : Nat} {β p q z : Pos n} {A B : Board n} {w : List (Pos n)}

def radius (β p : Pos n) := MD (emb β) (emb p)
def heat (β : Pos n) : List (Pos n) → Nat
  | [] => 0
  | u::s => radius β u + heat β s

theorem heat_add (u v : List (Pos n)) : heat β (u++v)=heat β u+heat β v := by
  induction u with
  | nil => simp [heat]
  | cons _ _ ih => simp [heat,ih,Nat.add_assoc]

theorem one_square {a b : Nat} (adj : b≤1+a) : b*b≤a*a+a+b := by
  by_cases small : b≤a
  · have sq := Nat.mul_le_mul small small
    omega
  have eq : b=a+1 := by omega
  rw [eq,Nat.succ_mul,Nat.mul_succ]
  omega

theorem slope (h : Walk β A p w B q) :
    let a := radius β p
    let b := radius β q
    b*b+b ≤ a*a+a+2*heat β w ∧ a*a+b ≤ b*b+a+2*heat β w := by
  induction h with
  | stop _ => simp [heat]
  | @step _ _ p r q xs _ e _ ih =>
    have f := one_square (show radius β r≤1+radius β p by unfold radius MD; unfold Adj at e; omega)
    have g := one_square (show radius β p≤1+radius β r by unfold radius MD; unfold Adj at e; omega)
    simp only [heat] at ih ⊢
    omega

theorem heat_closed (h : Walk β A β w id β) (wrong : A z≠z) :
    radius β z * radius β z ≤ heat β (β::w) := by
  obtain ⟨s,t,C,eq,pre,post⟩ := split_visit h (h.changed (Ne.symm wrong))
  have l := (slope pre).1
  have r := (slope post).2
  have zero : radius β β=0 := by simp [radius,MD]
  rw [zero] at l r
  rw [heat,eq,heat_add,zero]
  omega

#print axioms heat_closed
end TileNet.Separation

