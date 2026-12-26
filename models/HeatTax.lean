-- SPDX-License-Identifier: MIT
-- 把相邻两牌正反对置的数目视作附加势能。一次触碰一次只能解除一项。
import HeatMirror
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin.Heat
set_option maxHeartbeats 1100000
variable {n r s k : Nat} {x y : Normal n} {f : Nat → Nat} {g : Fin r → Nat}

noncomputable def mark (g : Fin r → Nat) (x : Normal n) (i : Fin r) :=
  @ite Nat (Mirror x (g i)) (Classical.propDecidable _) 1 0

noncomputable def tax (g : Fin r → Nat) (x : Normal n) :=
  total ((Belt.indices r).map (mark g x))

theorem yes {i : Fin r} (h : Mirror x (g i)) : mark g x i=1 := by rw [mark,if_pos h]
theorem no {i : Fin r} (h : ¬Mirror x (g i)) : mark g x i=0 := by rw [mark,if_neg h]

theorem intact {i : Fin r} (h : Mirror x (g i) → Mirror y (g i)) :
    mark g x i≤mark g y i := by
  by_cases e : Mirror x (g i)
  · rw [yes e,yes (h e)]; exact Nat.le_refl _
  rw [no e]
  exact Nat.zero_le _

theorem lose_one (e : RealEdge n x y) (one : ∀ i j, g i=g j → i=j)
    (i : Fin r) (old : Mirror x (g i)) (now : ¬Mirror y (g i)) :
    tax g x≤tax g y+1 ∧ score n y=score n x+1 := by
  obtain ⟨pos,change⟩ := lost e old now
  refine ⟨?_,change⟩
  let cut (j : Fin r) := if j=i then 0 else mark g x j
  have law := Belt.transfer (mark g x) cut (Belt.indices r) (Belt.index_fresh _)
    i (all_indices i) (by intro j ne; simp [cut,ne])
  have cost : cut i=0 := by simp [cut]
  rw [yes old,cost,Nat.add_zero] at law
  have rest (j : Fin r) (_ : j∈Belt.indices r) : cut j≤mark g y j := by
    dsimp only [cut]
    split
    · exact Nat.zero_le _
    rename_i different
    apply intact
    intro a
    apply Classical.byContradiction
    intro b
    have pos' := (lost e a b).1
    apply different
    apply one
    rcases pos' with p|p <;> rcases pos with q|q
    · exact single (show 0≤1 by decide) (show 0≤1 by decide) (p.symm.trans q)
    · exact single (show 0≤1 by decide) (show 1≤1 by decide) (p.symm.trans q)
    · exact single (show 1≤1 by decide) (show 0≤1 by decide) (p.symm.trans q)
    exact single (show 1≤1 by decide) (show 1≤1 by decide) (p.symm.trans q)
  unfold tax
  rw [law]
  exact Nat.add_le_add_right (total_mono _ _ _ rest) _

theorem step_tax (one : ∀ i j, g i=g j → i=j) (e : RealEdge n x y) :
    score n x+2*tax g x≤score n y+2*tax g y+1 := by
  by_cases drop : ∃ i, Mirror x (g i) ∧ ¬Mirror y (g i)
  · obtain ⟨i,a,b⟩ := drop
    obtain ⟨h,t⟩ := lose_one (g:=g) e one i a b
    omega
  have up : tax g x≤tax g y := by
    apply total_mono
    intro i _
    exact intact (fun a => Classical.byContradiction (fun b => drop ⟨i,a,b⟩))
  have := Geo.score_step e
  omega

theorem tax_path (one : ∀ i j, g i=g j → i=j) (p : Walk (RealEdge n) x k y) :
    score n x+2*tax g x≤score n y+2*tax g y+k := by
  induction p with
  | root => exact Nat.le_refl _
  | snoc _ e ih => have := step_tax (g:=g) one e; omega

theorem finish_tax (one : ∀ i j, g i=g j → i=j) (p : Walk (RealEdge n) x k (rowGoal n)) :
    score n x+2*tax g x≤k := by
  have h := tax_path (g:=g) one p
  have z : mark g (rowGoal n)=fun _=>0 := funext (fun _=>no (impossible _ _))
  have last : tax g (rowGoal n)=0 := by rw [tax,z,total_zero]
  rw [zero_score,last] at h
  omega

theorem all_pay (h : ∀ i, Mirror x (g i)) : tax g x=r := by
  have z : mark g x=fun _=>1 := funext (fun i=>yes (h i))
  have ones (l : List (Fin r)) : total (l.map (fun _=>1))=l.length := by
    induction l with
    | nil => rfl
    | cons i l ih => rw [List.map_cons,total,ih,List.length_cons,Nat.add_comm]
  rw [tax,z,ones,Belt.index_size]

def chosen (s : Nat) (f : Nat → Nat) (i : Fin r) := i.val*s+f i.val

theorem unique_choice (small : ∀ i, f i<s) :
    ∀ i j : Fin r, chosen s f i=chosen s f j → i=j := by
  intro i j e
  unfold chosen at e
  apply Fin.ext
  by_cases a : i.val<j.val
  · exact (Nat.ne_of_lt (advance_id a (small _) _) e).elim
  by_cases b : j.val<i.val
  · exact (Nat.ne_of_lt (advance_id b (small _) _) e.symm).elim
  omega

#print axioms finish_tax
end Geo.Basin.Heat
