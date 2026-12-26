-- SPDX-License-Identifier: MIT
import GridMiddleForm

/-!
任何不合法码字都可用全零见证。合法码字若没有见证，任意一位改动
都会落入自动满足的情形，且所有最近见证均要求方向为零。
-/
namespace Grid.Duo.Middle
open Physical PuzzleLogic SwitchCost
variable {q r d : Nat}

def Failed (f : Statement q (Fin r)) (hd : 1≤d) (w : Code q d) :=
  Matched hd w ∧ NoAnswer f (read hd w)

def flipBit {m : Nat} (i : Fin m) (w : Bits m) : Bits m :=
  fun j => if j=i then !(w j) else w j

theorem flip_cost {m : Nat} (i : Fin m) (w : Bits m) :
    distance w (flipBit i w)=1 := by
  unfold distance SwitchCost.count
  rw [total_single _ i]
  · simp [miss,flipBit]
  intro j ne
  simp [miss,flipBit,ne]

theorem automatic (f : Statement q (Fin r)) (hd : 1≤d)
    {w : Code q d} (out : ¬Matched hd w) :
    Directed (formula f hd) w (false,zeros r) := by
  rw [eval_formula]
  simp [out]

theorem at_center (f : Statement q (Fin r)) (hd : 1≤d) (x : Bits q) (y : Bits r) :
    Directed (formula f hd) (center d x) (true,y) ↔ Holds f x y := by
  rw [eval_formula,read_center]
  simp [fits hd]

theorem no_witness (f : Statement q (Fin r)) (hd : 1≤d) (w : Code q d) :
    Failed f hd w ↔ ¬∃ y, Directed (formula f hd) w y := by
  constructor
  · rintro ⟨m,h⟩ ⟨⟨z,y⟩,e⟩
    exact h ⟨y,((eval_formula f hd w z y).mp e).2 m⟩
  intro h
  have m : Matched hd w := Classical.byContradiction fun out => h ⟨_,automatic f hd out⟩
  refine ⟨m,?_⟩
  rintro ⟨y,e⟩
  exact h ⟨(true,y),(eval_formula f hd w true y).mpr ⟨iff_of_true rfl m,fun _ => e⟩⟩

theorem no_center (f : Statement q (Fin r)) (hd : 1≤d) (x : Bits q) :
    Failed f hd (center d x) ↔ NoAnswer f x := by
  rw [Failed,read_center]
  exact and_iff_right (fits hd x)

theorem neighbor (hd : 1≤d) {w : Code q d} (m : Matched hd w)
    (i : Fin (width q d)) : ¬Matched hd (flipBit i w) := by
  intro e
  have g := flip_cost i w
  have ne : w≠flipBit i w := by
    intro hit
    have z := ham_zero.mpr hit
    omega
  have bound := apart hd m e ne
  omega

theorem end_free (f : Statement q (Fin r)) (hq : 1≤q) (hd : 1≤d) (b : Bool) :
    Directed (formula f hd) (fun _ => b) (false,zeros r) := by
  apply automatic
  intro h
  have val := central d (read hd (fun _ : Fin (width q d) => b)) b
  have same := ham_zero.mpr (Eq.symm h)
  have := Nat.le_mul_of_pos_left q hd
  omega

theorem feasible (f : Statement q (Fin r)) (hq : 1≤q) (hd : 1≤d) :
    Feasible (Directed (formula f hd)) := ⟨_,_,end_free f hq hd false⟩

theorem nearby (f : Statement q (Fin r)) (hq : 1≤q) (hd : 1≤d)
    {w : Code q d} (fail : Failed f hd w) :
    Nearest (Directed (formula f hd)) w 1 := by
  let i := start hd (⟨0,hq⟩ : Fin q)
  refine ⟨⟨_,_,automatic f hd (neighbor hd fail.1 i),flip_cost _ _⟩,?_⟩
  intro v y good
  have ne : distance w v≠0 := by
    intro z
    have e := ham_zero.mp z
    subst v
    exact (no_witness f hd w).mp fail ⟨_,good⟩
  omega

theorem best_here (f : Statement q (Fin r)) (hd : 1≤d)
    {w : Code q d} (ok : ¬Failed f hd w) :
    Nearest (Directed (formula f hd)) w 0 := by
  have some : ∃ y, Directed (formula f hd) w y :=
    Classical.byContradiction fun e => ok ((no_witness _ _ _).mpr e)
  obtain ⟨y,e⟩ := some
  exact ⟨⟨w,y,e,ham_refl _⟩,fun _ _ _ => Nat.zero_le _⟩

#print axioms automatic
#print axioms at_center
#print axioms no_witness
#print axioms no_center
#print axioms neighbor
#print axioms end_free
#print axioms nearby
#print axioms best_here

end Grid.Duo.Middle
