-- SPDX-License-Identifier: MIT
-- 逐级拼成阶梯。同一级内部两直线只在关口衔接，不同级由互不相交的列区间分开。
import MDStairStage
namespace MDStair
open ClearRows Parking OptimalSearch Belt.Reversed MDPad
namespace Grid
variable {k D i j m : Nat} {p : Pos}

def stairs (k D i : Nat) : Nat → List Pos
  | 0 => []
  | m+1 => stage k D i ++ stairs k D (i+1) m

theorem stairs_length (k D i m : Nat) : (stairs k D i m).length = 2*(m*D) := by
  induction m generalizing i with
  | zero => simp [stairs]
  | succ m ih =>
    rw [stairs,List.length_append,ih,stage,List.length_append,run_length,run_length]
    have z : (m+1)*D=m*D+D := Nat.succ_mul _ _
    omega

theorem stairs_trail (k D i m : Nat) :
    Trail (vertex k D i) (stairs k D i m) (vertex k D (i+m)) := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    rw [stairs,show i+m.succ=i+1+m by omega]
    exact (stage_trail _ _ _).join (ih _)

theorem stairs_mem : p ∈ stairs k D i m ↔ ∃ j, i≤j ∧ j<i+m ∧ p∈stage k D j := by
  induction m generalizing i with
  | zero => simp [stairs]; intro; omega
  | succ m ih =>
    rw [stairs,memJoin,ih]
    constructor
    · rintro (h | ⟨j,u,v,a⟩)
      · exact ⟨i,by omega,by omega,h⟩
      exact ⟨j,by omega,by omega,a⟩
    rintro ⟨j,u,v,h⟩
    by_cases t : i=j
    · subst j; exact .inl h
    exact .inr ⟨j,by omega,by omega,h⟩

theorem stairs_clean (k D i m : Nat) : Distinct (stairs k D i m) := by
  induction m generalizing i with
  | zero => trivial
  | succ m ih =>
    refine cleanJoin (stage_clean k D i) (ih (i+1)) ?_
    intro p a b
    obtain ⟨j,lo,_,v⟩ := stairs_mem.mp b
    have u := stage_box a
    have t := stage_box v
    have g := col_gap D (show i<j from lo)
    omega

theorem stair_in (h : p∈stairs k D 0 k) : ∃ j, j<k ∧ p∈stage k D j := by
  obtain ⟨i,_,u,v⟩ := stairs_mem.mp h
  exact ⟨i,by omega,v⟩

theorem stair_row (h : p∈stairs k D 0 k) (r : p.1=span k D) : p.2=D+1 := by
  obtain ⟨i,lt,t⟩ := stair_in h
  have d := stage_box t
  have idx : i=0 := by
    by_cases e : D=0
    · omega
    by_cases eq : i=0
    · exact eq
    have a := row_gap k D (show 0<i by omega)
    simp [row] at a d
    omega
  subst i
  rw [stage,memJoin] at t
  rcases t with t|t
  · obtain ⟨_,_,rfl⟩ := run_mem.mp t; simp [rise,col]
  obtain ⟨_,_,rfl⟩ := run_mem.mp t
  simp [across,row] at r
  omega

theorem stair_col (h : p∈stairs k D 0 k) : p.2 < span k D := by
  obtain ⟨i,lt,t⟩ := stair_in h
  have d := stage_box t
  have a := axes lt D
  omega

end Grid
end MDStair
