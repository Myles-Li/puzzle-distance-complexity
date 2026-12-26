-- SPDX-License-Identifier: MIT
-- 构造实物阶梯环，空格所在的始末角不重复计入路径。
import MDStairBorder
namespace MDStair
open ClearRows Parking OptimalSearch Belt.Reversed MDPad
namespace Grid
variable {k D : Nat} {p : Pos}

def interior (k D : Nat) := match perimeter k D with
  | [] => []
  | _::l => l

theorem run_succ (f : Nat → Pos) (t : Nat) :
    run f (t+1)= f 0 :: run (fun j => f (j+1)) t := rfl

theorem perimeter_form (u : 2≤k*D) :
    ∃ xs, perimeter k D = corner (span k D)::head (span k D)::(xs++[tail (span k D)]) := by
  obtain ⟨t,e⟩ : ∃ t, k*D=t+2 := ⟨k*D-2,by omega⟩
  have g : right k D (t+1)=tail (span k D) := by
    simp only [right,tail,span_eq]
    apply Prod.ext <;> simp only <;> omega
  have b : bottom k D 0 = corner (span k D) := by simp [bottom,corner]
  have h : bottom k D 1 = head (span k D) := by simp [bottom,head]
  rw [perimeter,e,run_last (right k D) (t+1),g,
    run_succ (bottom k D) (t+1),run_succ (fun i => bottom k D (i+1)) t]
  simp only [b,show 0+1=1 from rfl,h,List.cons_append]
  simp only [← List.append_assoc]
  exact ⟨_,rfl⟩

theorem peel (u : 2≤k*D) :
    perimeter k D = corner (span k D)::interior k D := by
  obtain ⟨xs,e⟩ := perimeter_form u
  rw [interior,e]

theorem finish (u : 2≤k*D) :
    ∃ xs, interior k D=head (span k D)::(xs++[tail (span k D)]) := by
  obtain ⟨xs,e⟩ := perimeter_form u
  rw [interior,e]; exact ⟨xs,rfl⟩

theorem interior_len (u : 2≤k*D) :
    (interior k D).length+1=4*(k*D) := by
  have h := perimeter_length k D
  rw [peel u,List.length_cons] at h
  exact h

theorem inside_go (u : 2≤k*D) :
    Chain (corner (span k D)) (interior k D) (corner (span k D)) := by
  have h := perimeter_trail k D
  rw [peel u] at h
  exact h.2

theorem inside_clean (u : 2≤k*D) :
    Distinct (corner (span k D)::interior k D) := by
  rw [← peel u]; exact perimeter_clean _ _

theorem inside_fit (u : 2≤k*D) (m : p∈interior k D) : InBoard (span k D) p := by
  apply perimeter_fit
  rw [peel u]
  exact List.mem_cons_of_mem _ m

theorem inside_gate {i : Nat} (u : 2≤k*D) (d : 0<D) (h : i<k) :
    gate k D i ∈ interior k D := by
  have t := perimeter_gate h d
  rw [peel u] at t
  rcases List.mem_cons.mp t with eq|m
  · have a := axes h D
    simp only [gate,row_succ,corner,Prod.mk.injEq] at eq
    omega
  exact m

theorem inside_avoid {n i : Nat} (u : 2≤k*D) (h : i<k) (w : n+4*k+8≤D)
    (m : p∈corner (span k D)::diag (span k D)::interior k D) :
    ¬ Core n (gate k D i) p := by
  intro q
  have t := outside h w q.1
  rcases List.mem_cons.mp m with rfl|m
  · simp only [corner] at t; omega
  rcases List.mem_cons.mp m with rfl|m
  · simp only [diag] at t; omega
  exact perimeter_avoid h w (by rw [peel u]; exact List.mem_cons_of_mem _ m) q

end Grid
end MDStair
