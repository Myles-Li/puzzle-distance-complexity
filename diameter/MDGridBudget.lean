-- SPDX-License-Identifier: MIT
-- 取字长足以容纳盘面地址，按已编号的表项读写和有界模板计费。
-- 此处给出构表程序的预算，并不把 Lean 的规约次数当作字操作。
import MDTableCharges
namespace MDGrid.Tables
open MDScene DirectedTRVB MDBudget
variable {T C : Type} [DecidableEq T] [DecidableEq C] (N : MDFlow.Net T C)

theorem tally_formula (m w x : Nat) :
    tally m w x =
      1312*(m*m)+3072*(w*m)+4*(w*w)+240*x+2578*m+471 := by
  simp only [tally,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc]
  omega

theorem area_formula (w : Nat) : (17*w+55)*(17*w+55)=
    289*(w*w)+1870*w+3025 := by
  simp only [Nat.add_mul,Nat.mul_add]
  rw [Nat.mul_assoc 17 w,Nat.mul_left_comm w 17]
  omega

theorem tally_bound (m w x : Nat) (l : 8*m≤3*w) (u : x≤m*m) :
    tally m w x ≤ 5*((17*w+55)*(17*w+55)) := by
  have a := Nat.mul_le_mul l l
  have b := Nat.mul_le_mul_left w l
  have h (p q r s : Nat) : p*r*(q*s)=(p*q)*(r*s) := by
    rw [Nat.mul_assoc,Nat.mul_left_comm r q,← Nat.mul_assoc]
  rw [h 8 8 m m,h 3 3 w w] at a
  rw [Nat.mul_left_comm,Nat.mul_left_comm w 3] at b
  rw [tally_formula,area_formula]
  have t := Nat.zero_le (w*w)
  omega

theorem area :
    (build N).val=spec N ∧
    (build N).time≤5*((layout N).n*(layout N).n) := by
  refine ⟨generated N,?_⟩
  rw [exact_time]
  apply tally_bound
  · rw [pins_len,width,gates]; omega
  have u := cross_count N
  omega

theorem bound :
    (build N).val=spec N ∧
    (build N).time≤2000*((layout N).n*(layout N).n) :=
  ⟨generated N,Nat.le_trans (area N).2 (Nat.mul_le_mul_right _ (by decide))⟩

end MDGrid.Tables
#print axioms MDGrid.Tables.area
#print axioms MDGrid.Tables.bound
