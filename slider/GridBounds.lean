-- SPDX-License-Identifier: MIT
import GridPanel
import HammingMotion

/-!
完整方块和两格内移动的统一界。由零件不交得到格数界，
与布线放大公式相合得到不依赖 SAT 可行性的显式路径阈值界。
-/
namespace Grid
open TileCharge Physical SwitchCost PuzzleLogic Upper.Forge
variable {m n : Nat} {k : Kit} {w : Wires m} {β : Pos n} {d : RootPlan} {B : Board n}

theorem row_length (x : Int) (l : Nat) : (cellsRow x l).length = l := by
  induction l with
  | zero => rfl
  | succ l ih => simp [cellsRow,ih]

theorem grid_length (n l : Nat) : (cellsGrid n l).length = n*l := by
  induction l with
  | zero => simp [cellsGrid]
  | succ l ih =>
    rw [cellsGrid,List.length_append,row_length,ih,Nat.mul_succ,Nat.add_comm]

theorem cover_length (ms : List Mark) : (coverList ms).length = 4*ms.length := by
  induction ms with
  | nil => rfl
  | cons t ms ih =>
    rw [coverList,List.length_append,List.length_cons,ih,Nat.mul_succ]
    exact Nat.add_comm _ _

theorem area (st : RootStatic d β B) : 4*d.marks.length ≤ n*n := by
  rw [← cover_length,← grid_length n n]
  apply subset_length _ _ st.unique
  intro x hx
  obtain ⟨t,ht,pos⟩ := cover_parts _ _ hx
  obtain ⟨a,b,c,e⟩ := squareSites (st.square _ ht)
  simp only [Mark.labels,List.mem_cons,List.not_mem_nil,or_false] at pos
  apply cells_cover
  rcases pos with rfl | rfl | rfl | rfl <;> assumption

theorem allowance (s : Spec k n) : 40*k.plan.allowance + 4032 < n := by
  have room := s.room
  have spare := s.frame.room
  have wide := k.size.wide
  omega


namespace Family
variable (a : Family w k n)

theorem size_budget (home : emb β = corner0) (width : m ≤ k.M) :
    20*(a.K + 2*m) + 4032 < 30*(n*n) + n := by
  let z := zeros m
  have blocks := area (a.static home z)
  have extra : 40*(a.root z).allowance + 4032 < n := allowance (a.template z)
  have cap := a.budget width z
  rw [RootPlan.limit,RootPlan.base] at cap
  omega

theorem simple_budget (home : emb β = corner0) (width : m ≤ k.M) :
    a.K + 2*m ≤ 2*(n*n) := by
  have size := a.size_budget home width
  have pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) β.1.isLt
  have bound : n ≤ n*n := Nat.le_mul_of_pos_right n pos
  omega

theorem displacement (home : emb β = corner0) (z : Bits m) (p : Pos (a.panel home).side) :
    MD (emb ((a.panel home).board z p)) (emb p) ≤ 2 :=
  rotated_distance (a.static home z) (a.cover z) p

#print axioms area
#print axioms size_budget
#print axioms simple_budget
#print axioms displacement
end Family

end Grid
