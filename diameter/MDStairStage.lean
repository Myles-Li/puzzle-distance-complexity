-- SPDX-License-Identifier: MIT
-- 每一级先上行再右行。右行的首格即关口，末格仍在本级的列区间内。
import MDStairMarks
namespace MDStair
open ClearRows Parking OptimalSearch Belt.Reversed MDPad
namespace Grid
variable {k D i j : Nat} {p : Pos}

def rise (k D i t : Nat) : Pos := (row k D i - t,col D i)
def across (k D i t : Nat) : Pos := (row k D (i+1),col D i+t)
def stage (k D i : Nat) := run (rise k D i) D ++ run (across k D i) D
def vertex (k D i : Nat) : Pos := (row k D i,col D i)

theorem stage_trail (k D i : Nat) :
    Trail (vertex k D i) (stage k D i) (vertex k D (i+1)) := by
  have a := run_trail (rise k D i) (fun j => by simp [Adj,rise]; omega) D
  have b := run_trail (across k D i) (fun j => by simp [Adj,across]; omega) D
  have t : rise k D i D=across k D i 0 := by simp [rise,across,row_succ]
  have u : rise k D i 0=vertex k D i := by simp [rise,vertex]
  have v : across k D i D=vertex k D (i+1) := by simp [across,vertex,col_succ]
  rw [t,u] at a
  rw [v] at b
  exact a.join b

theorem stage_box (h : p ∈ stage k D i) :
    row k D (i+1) ≤ p.1 ∧ p.1 ≤ row k D i ∧ col D i ≤ p.2 ∧ p.2 < col D i+D := by
  rw [row_succ]
  rcases memJoin.mp h with a|b
  · obtain ⟨t,lt,rfl⟩ := run_mem.mp a
    simp only [rise]; omega
  obtain ⟨t,lt,rfl⟩ := run_mem.mp b
  simp only [across,row_succ]; omega

theorem stage_clean (k D i : Nat) : Distinct (stage k D i) := by
  refine cleanJoin (run_clean _ ?_ _) (run_clean _ ?_ _) ?_
  · intro x y eq
    simp only [rise,Prod.mk.injEq] at eq; omega
  · intro x y eq
    simp only [across,Prod.mk.injEq] at eq; omega
  intro p a b
  obtain ⟨t,lt,rfl⟩ := run_mem.mp a
  obtain ⟨s,_,e⟩ := run_mem.mp b
  simp only [rise,across,row_succ,Prod.mk.injEq] at e
  omega

theorem stage_gate (k i : Nat) (d : 0<D) : gate k D i ∈ stage k D i :=
  memJoin.mpr (.inr (run_mem.mpr ⟨0,d,by simp [gate,across]⟩))

theorem stage_fit (lt : i<k) (h : p∈stage k D i) : InBoard (span k D) p := by
  have a := stage_box h
  have b := axes lt D
  unfold InBoard; omega

theorem stage_avoid {m : Nat} (w : m+4*k+8≤D) (a : p∈stage k D i)
    (b : Core m (gate k D j) p) : False := by
  have t := stage_box a
  have u := old_box b.1
  simp only [gate] at u
  by_cases h : i<j
  · have x := row_gap k D (Nat.succ_lt_succ h)
    change row k D (j+1)+D ≤ row k D (i+1) at x
    omega
  by_cases r : j<i
  · have x := col_gap D r; omega
  have eq : i=j := by omega
  subst j
  exact b.2 (Prod.ext (by simp only [gate]; omega) (by simp only [gate]; omega))

end Grid
end MDStair
