-- SPDX-License-Identifier: MIT
-- 底边从角向左，右边由上往下。两个外边的末端都由下一部分承接。
import MDStairLevels
namespace MDStair
open ClearRows Parking OptimalSearch Belt.Reversed MDPad
namespace Grid
variable {k D : Nat} {p : Pos}

def bottom (k D t : Nat) : Pos := (span k D,(span k D:Int)-t)
def right (k D t : Nat) : Pos := ((D:Int)+1+t,span k D)
def perimeter (k D : Nat) :=
  run (bottom k D) (k*D) ++ (stairs k D 0 k ++ run (right k D) (k*D))

theorem bottom_range (h : p ∈ run (bottom k D) (k*D)) :
    p.1=span k D ∧ (D:Int)+1<p.2 ∧ p.2≤span k D := by
  obtain ⟨i,t,rfl⟩ := run_mem.mp h
  simp only [bottom,span_eq,true_and]; omega

theorem right_range (h : p ∈ run (right k D) (k*D)) :
    p.2=span k D ∧ (D:Int)+1≤p.1 ∧ p.1<span k D := by
  obtain ⟨i,t,rfl⟩ := run_mem.mp h
  simp only [right,span_eq,true_and]; omega

theorem perimeter_length (k D : Nat) : (perimeter k D).length=4*(k*D) := by
  rw [perimeter,List.length_append,List.length_append,run_length,run_length,stairs_length]
  omega

theorem perimeter_in : p ∈ perimeter k D ↔
    p∈run (bottom k D) (k*D) ∨ p∈stairs k D 0 k ∨ p∈run (right k D) (k*D) := by
  rw [perimeter,memJoin,memJoin]

theorem perimeter_trail (k D : Nat) :
    Trail (corner (span k D)) (perimeter k D) (corner (span k D)) := by
  have a := run_trail (bottom k D) (fun j => by simp [bottom,Adj] <;> omega) (k*D)
  have b := run_trail (right k D) (fun j => by simp [right,Adj] <;> omega) (k*D)
  have c := stairs_trail k D 0 k
  have f : bottom k D 0=corner (span k D) := by simp [bottom,corner]
  have g : bottom k D (k*D)=vertex k D 0 := by
    simp [bottom,vertex,row,col,span_eq] <;> omega
  have u : right k D 0=vertex k D k := by
    rw [vertex,row_end,col_end]; simp [right]
  have v : right k D (k*D)=corner (span k D) := by
    simp [right,corner,span_eq] <;> omega
  rw [f,g] at a
  rw [u,v] at b
  rw [Nat.zero_add] at c
  exact a.join (c.join b)

theorem perimeter_clean (k D : Nat) : Distinct (perimeter k D) := by
  have a := run_clean (bottom k D) (fun i j h => by simp [bottom] at h <;> omega) (k*D)
  have b := run_clean (right k D) (fun i j h => by simp [right] at h <;> omega) (k*D)
  refine cleanJoin a (cleanJoin (stairs_clean _ _ _ _) b ?_) ?_
  · intro p m u
    have v := stair_col m
    have w := right_range u
    omega
  intro p m u
  have f := bottom_range m
  rcases memJoin.mp u with h|h
  · have v := stair_row h f.1 <;> omega
  have v := right_range h <;> omega

theorem perimeter_fit (h : p∈perimeter k D) : InBoard (span k D) p := by
  rcases perimeter_in.mp h with m|m|m
  · have v := bottom_range m; unfold InBoard; omega
  · obtain ⟨i,lt,t⟩ := stair_in m
    exact stage_fit lt t
  have v := right_range m; unfold InBoard; omega

theorem perimeter_gate {i : Nat} (h : i<k) (d : 0<D) : gate k D i ∈ perimeter k D :=
  perimeter_in.mpr (.inr (.inl (stairs_mem.mpr ⟨i,by omega,by omega,stage_gate k i d⟩)))

theorem outside {n i : Nat} (h : i<k) (w : n+4*k+8≤D)
    (o : Old n (gate k D i) p) : p.1+1 < span k D ∧ p.2+1 < span k D := by
  have t := old_box o
  simp only [gate,row_succ] at t
  have f := axes h D
  omega

theorem perimeter_avoid {n i : Nat} (h : i<k) (w : n+4*k+8≤D)
    (u : p∈perimeter k D) (v : Core n (gate k D i) p) : False := by
  have q := outside h w v.1
  rcases perimeter_in.mp u with m|m|m
  · have a := bottom_range m; omega
  · obtain ⟨j,_,t⟩ := stair_in m
    exact stage_avoid w t v
  have a := right_range m; omega

end Grid
end MDStair
