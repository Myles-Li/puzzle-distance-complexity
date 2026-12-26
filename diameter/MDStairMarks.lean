-- SPDX-License-Identifier: MIT
-- 关口 i 的行是入口行减 D，列是 D+1+iD。角上旧盘向上、向左延伸。
import MDStairTrail
namespace MDStair
open ClearRows Parking OptimalSearch Belt.Reversed MDPad
namespace Grid
variable {k D i j : Nat}

def row (k D i : Nat) : Int := (span k D:Int) - (i*D:Nat)
def col (D i : Nat) : Int := (D:Int)+1+(i*D:Nat)
def gate (k D i : Nat) : Pos := (row k D (i+1),col D i)

theorem row_succ (k D i : Nat) : row k D (i+1) = row k D i - D := by
  unfold row
  rw [Nat.succ_mul]
  omega

theorem col_succ (D i : Nat) : col D (i+1) = col D i + D := by
  unfold col
  rw [Nat.succ_mul]
  omega

theorem row_gap (k D : Nat) (h : i<j) : row k D j+D ≤ row k D i := by
  have a := Nat.mul_le_mul_right D h
  rw [Nat.succ_mul] at a
  unfold row
  omega

theorem col_gap (D : Nat) (h : i<j) : col D i+D ≤ col D j := by
  have a := Nat.mul_le_mul_right D h
  rw [Nat.succ_mul] at a
  unfold col
  omega

theorem span_eq (k D : Nat) : span k D=k*D+D+1 := by rw [span,Nat.succ_mul]

theorem row_end (k D : Nat) : row k D k=(D:Int)+1 := by
  rw [row,span_eq]; omega

theorem col_end (k D : Nat) : col D k=(span k D:Int) := by
  rw [col,span_eq]; omega

theorem axes (h : i<k) (D : Nat) :
    (D:Int)+1 ≤ row k D (i+1) ∧ row k D i ≤ span k D ∧
    (D:Int)+1 ≤ col D i ∧ col D i+D ≤ span k D := by
  have c := col_gap D h
  rw [col_end] at c
  have a : (i+1)*D ≤ k*D := Nat.mul_le_mul_right D h
  have t := Nat.zero_le (i*D)
  unfold row col
  rw [span_eq]
  unfold col at c
  rw [span_eq] at c
  omega

theorem gate_formula (h : i<k) (D : Nat) :
    gate k D i=((span k D:Int)-((i+1)*D:Nat),(span k D:Int)-((k-i)*D:Nat)) := by
  unfold gate row col
  rw [span_eq]
  have m : (k-i)*D+i*D=k*D := by
    rw [← Nat.add_mul,Nat.sub_add_cancel (Nat.le_of_lt h)]
  apply Prod.ext <;> simp only <;> omega

theorem old_box {n : Nat} {o p : Pos} (a : Old n o p) :
    o.1-n < p.1 ∧ p.1 ≤ o.1 ∧ o.2-n < p.2 ∧ p.2 ≤ o.2 := by
  simp only [Old,InBoard,undo] at a
  omega

theorem old_ok {n : Nat} {p : Pos} (h : i<k) (wide : n+4*k+8≤D)
    (a : Old n (gate k D i) p) : InBoard (span k D) p ∧ p≠corner (span k D) := by
  have b := old_box a
  simp only [gate,row_succ] at b
  have u := axes h D
  rw [row_succ] at u
  constructor
  · unfold InBoard; omega
  intro e
  rw [e] at b
  simp only [corner] at b
  omega

theorem apart_near {n m : Nat} {z : Pos} (h : i<j) (wide : m+4*k+8≤D)
    (a : Near k n (gate k D i) z) (b : Near k m (gate k D j) z) : False := by
  obtain ⟨p,hp,dp⟩ := a
  obtain ⟨q,hq,dq⟩ := b
  have u := old_box hp
  have v := old_box hq
  simp only [gate] at u v
  have r := col_gap D h
  unfold Geo.md at dp dq
  omega

theorem near_eq {n : Fin k → Nat} {i j : Fin k} {z : Pos}
    (w : ∀ i, n i + 4*k + 8 ≤ D)
    (a : Near k (n i) (gate k D i) z) (b : Near k (n j) (gate k D j) z) : i=j := by
  apply Fin.ext
  by_cases h : i.val<j.val
  · exact False.elim (apart_near h (w j) a b)
  by_cases t : j.val<i.val
  · exact False.elim (apart_near t (w i) b a)
  omega

end Grid
end MDStair
