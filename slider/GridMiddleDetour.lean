-- SPDX-License-Identifier: MIT
import GridMiddleThree

/-!
相差两个自由位的两个便宜盘若没有便宜的中间点，取第三个自由位。
先改变它，穿过原来的两个方向，最后把它改回来。
-/
namespace Grid.Duo.Middle
open Physical PuzzleLogic SwitchCost
variable {q r d m : Nat} {u v : Code q d}

theorem spare (room : 3≤m) (i j : Fin m) : ∃ k, k≠i ∧ k≠j := by
  let a : Fin m := ⟨0,by omega⟩
  let b : Fin m := ⟨1,by omega⟩
  let c : Fin m := ⟨2,by omega⟩
  by_cases x : a≠i ∧ a≠j
  · exact ⟨a,x⟩
  by_cases y : b≠i ∧ b≠j
  · exact ⟨b,y⟩
  have av : a.val=0 := rfl
  have bv : b.val=1 := rfl
  have cv : c.val=2 := rfl
  exact ⟨c,by omega⟩

theorem flip_twice (i : Fin m) (x : Bits m) : flipBit i (flipBit i x)=x := by
  funext j
  by_cases h : j=i <;> simp [flipBit,h]

theorem two_changes (dist : distance u v=2)
    {i j : Fin (width q d)} (ne : i≠j) (a : u i≠v i) (b : u j≠v j) :
    flipBit j (flipBit i u)=v := by
  have h : flipBit i u j≠v j := by rw [flipBit,if_neg (Ne.symm ne)]; exact b
  have x := closer i a
  have y := closer j h
  exact ham_zero.mp (by omega)

theorem detour (f : Statement q (Fin r)) (hq : 1≤q) (hd : 1≤d)
    (space : 3≤width q d) (first : ¬Failed f hd u) (last : ¬Failed f hd v)
    (dist : distance u v=2) {i j : Fin (width q d)} (ne : i≠j)
    (a : u i≠v i) (b : u j≠v j) (hi : Failed f hd (flipBit i u))
    (hj : Failed f hd (flipBit j u)) : CheapEdits f hd u v 4 := by
  obtain ⟨k,ki,kj⟩ := spare space i j
  have start := at_most_two f hd (flip_cost i u) (flip_cost j u) (flip_cost k u)
    (flip_apart ne _) (flip_apart (Ne.symm kj) _) (flip_apart ki _) hi hj
  have mid := independent f hd hi (flip_cost k _)
  have hi' : Failed f hd (flipBit j v) := by
    rw [←two_changes dist ne a b,flip_twice]
    exact hi
  have hj' : Failed f hd (flipBit i v) := by
    rw [←two_changes dist (Ne.symm ne) b a,flip_twice]
    exact hj
  have finish := at_most_two f hd (flip_cost i v) (flip_cost j v) (flip_cost k v)
    (flip_apart ne _) (flip_apart (Ne.symm kj) _) (flip_apart ki _) hj' hi'
  have near : distance (flipBit i u) v=1 := by have := closer i a; omega
  have first_step := continue_to f hq hd (begin_at f hq hd first) (flip_cost k u) start
  have cross := continue_to f hq hd first_step
    ((flip_iso k u _).trans (flip_cost i u)) mid
  have out := continue_to f hq hd cross ((flip_iso k _ _).trans near) finish
  exact continue_to f hq hd out ((Valley.commute _ _).trans (flip_cost k v)) last

theorem length_two (f : Statement q (Fin r)) (hq : 1≤q) (hd : 1≤d) (space : 3≤width q d)
    (first : ¬Failed f hd u) (last : ¬Failed f hd v) (dist : distance u v=2) :
    CheapEdits f hd u v 2 ∨ CheapEdits f hd u v 4 := by
  have via (i) (diff : u i≠v i) (cheap : ¬Failed f hd (flipBit i u)) :
      CheapEdits f hd u v 2 := by
    have near := closer i diff
    have mid := continue_to f hq hd (begin_at f hq hd first) (flip_cost i u) cheap
    exact continue_to f hq hd mid (by omega) last
  obtain ⟨i,j,a,b,ne⟩ := two_edits (Nat.le_of_eq dist.symm)
  by_cases hi : Failed f hd (flipBit i u)
  · by_cases hj : Failed f hd (flipBit j u)
    · exact .inr (detour f hq hd space first last dist
        (fun e => ne (congrArg (fun z => flipBit z u) e)) a b hi hj)
    exact .inl (via j b hj)
  exact .inl (via i a hi)

theorem low_path (f : Statement q (Fin r)) (hq : 1≤q) (hd : 1≤d) (space : 3≤width q d)
    (first : ¬Failed f hd u) (last : ¬Failed f hd v) :
    CheapEdits f hd u v (distance u v) ∨
      (distance u v=2 ∧ CheapEdits f hd u v 4) := by
  by_cases big : 3≤distance u v
  · exact .inl (long_path f hq hd first last big)
  by_cases pair : distance u v=2
  · rw [pair]
    exact (length_two f hq hd space first last pair).imp id (fun path => ⟨rfl,path⟩)
  left
  by_cases eq : u=v
  · subst v
    rw [ham_refl]
    exact begin_at f hq hd first
  have ne : distance u v≠0 := fun e => eq (ham_zero.mp e)
  have edge : distance u v=1 := by omega
  rw [edge]
  exact continue_to f hq hd (begin_at f hq hd first) edge last

#print axioms two_changes
#print axioms detour
#print axioms length_two
#print axioms low_path

end Grid.Duo.Middle
