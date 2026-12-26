-- SPDX-License-Identifier: MIT
-- 主接口。给定每一个旧方盘边长和公用间距，直接输出可计算的阶梯环。
import MDStairClose
namespace MDStair
open ClearRows Parking OptimalSearch Belt.Reversed MDPad Grid
variable {k : Nat}

theorem stride (n : Fin k → Nat) (D : Nat) (pos : 1≤k)
    (wide : ∀ i, n i+4*k+8≤D) : 0<D ∧ 2≤k*D ∧ 2≤span k D := by
  have s := wide ⟨0,pos⟩
  have t := Nat.mul_le_mul_right D pos
  rw [Nat.one_mul] at t
  rw [span_eq]
  omega

def make (n : Fin k → Nat) (D : Nat) (pos : 1≤k) (ok : ∀ i, 0<n i)
    (wide : ∀ i, n i+4*k+8≤D) : Ring n (span k D) where
  o i := gate k D i.val
  cells := interior k D
  positive := pos
  sides := ok
  big := (stride n D pos wide).2.2
  ends := finish (stride n D pos wide).2.1
  route := inside_go (stride n D pos wide).2.1
  clean := inside_clean (stride n D pos wide).2.1
  valid _ := inside_fit (stride n D pos wide).2.1
  gates i := inside_gate (stride n D pos wide).2.1 (stride n D pos wide).1 i.isLt
  fits i _ := old_ok i.isLt (wide i)
  avoid i _ := inside_avoid (stride n D pos wide).2.1 i.isLt (wide i)
  sep _ _ _ := near_eq wide

variable (n : Fin k → Nat) (D : Nat) (pos : 1≤k)
    (ok : ∀ i, 0<n i) (wide : ∀ i, n i+4*k+8≤D)

theorem make_length : (make n D pos ok wide).cells.length + 1=4*(k*D) :=
  interior_len (stride n D pos wide).2.1

theorem make_gate (i : Fin k) :
    (make n D pos ok wide).o i =
      ((span k D:Int)-((i.val+1)*D:Nat),(span k D:Int)-((k-i.val)*D:Nat)) :=
  gate_formula i.isLt D

end MDStair
#print axioms MDStair.make
#print axioms MDStair.make_length
#print axioms MDStair.make_gate
