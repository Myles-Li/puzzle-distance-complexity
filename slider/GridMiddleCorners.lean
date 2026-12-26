-- SPDX-License-Identifier: MIT
import GridMiddleMetric

/-!
任意重复次数下，同一个补全的邻居最多两个是费用较高的补全。
若有三个，回读原字后就得到三个两两相邻的超立方体顶点。
-/
namespace Grid.Duo.Middle
open Physical PuzzleLogic SwitchCost
variable {q r d m : Nat} {x y z : Bits m} {u v w : Code q d}

theorem even_triangle (x y z : Bits m) :
    ∃ k, distance x y+distance y z+distance z x=k+k := by
  let g := fun i : Fin m => if x i=y i ∧ y i=z i then 0 else 1
  refine ⟨total m g,?_⟩
  unfold distance SwitchCost.count
  rw [←total_add,←total_add,←total_add]
  apply congrArg (total m)
  funext i
  simp only [g,miss]
  cases x i <;> cases y i <;> cases z i <;> decide

theorem read_edge (hd : 1≤d) (a : Matched hd u) (b : Matched hd v)
    (ne : u≠v) (near : distance u v≤2) :
    distance (read hd u) (read hd v)=1 := by
  have diff : read hd u≠read hd v :=
    fun e => ne (a.trans ((congrArg (center d) e).trans b.symm))
  have pos : distance (read hd u) (read hd v)≠0 :=
    fun e => diff (ham_zero.mp e)
  have eq : distance u v=2*d*distance (read hd u) (read hd v) :=
    calc
      distance u v=distance (center d (read hd u)) (center d (read hd v)) :=
        (congrArg (fun t => distance t v) a).trans (congrArg (distance _) b)
      _ = _ := separation _ _ _
  have ge := Nat.le_mul_of_pos_left (distance (read hd u) (read hd v)) hd
  rw [Nat.mul_assoc] at eq
  omega

theorem adjacent_pair (a : distance x y=1) (b : distance x z=1) : distance y z≤2 := by
  have t := Valley.triangle y x z
  rw [Valley.commute y x] at t
  omega

theorem at_most_two (f : Statement q (Fin r)) (hd : 1≤d) {a : Code q d}
    (near1 : distance a u=1) (near2 : distance a v=1) (near3 : distance a w=1)
    (uv : u≠v) (vw : v≠w) (wu : w≠u)
    (h : Failed f hd u) (k : Failed f hd v) : ¬Failed f hd w := by
  intro l
  have r := read_edge hd h.1 k.1 uv (adjacent_pair near1 near2)
  have s := read_edge hd k.1 l.1 vw (adjacent_pair near2 near3)
  have t := read_edge hd l.1 h.1 wu (adjacent_pair near3 near1)
  obtain ⟨_,eq⟩ := even_triangle (read hd u) (read hd v) (read hd w)
  omega

theorem flip_apart {i j : Fin m} (ne : i≠j) (a : Bits m) :
    flipBit i a≠flipBit j a := by
  intro e
  have b := congrFun e i
  rw [flipBit,flipBit,if_pos rfl,if_neg ne] at b
  cases hi : a i <;> rw [hi] at b <;> contradiction

theorem flip_swap (i j : Fin m) (a : Bits m) :
    flipBit i (flipBit j a)=flipBit j (flipBit i a) := by
  funext k
  by_cases ki : k=i <;> by_cases kj : k=j <;> simp [flipBit,ki,kj] <;> split <;> simp

theorem flip_iso (i : Fin m) (a b : Bits m) :
    distance (flipBit i a) (flipBit i b)=distance a b := by
  have e : miss (flipBit i a) (flipBit i b)=miss a b := by
    funext j
    by_cases h : j=i
    · simp only [miss,flipBit,if_pos h]
      cases a j <;> cases b j <;> rfl
    simp [miss,flipBit,h]
  rw [distance,distance,e]

theorem independent (f : Statement q (Fin r)) (hd : 1≤d)
    (h : Failed f hd u) (edge : distance u v=1) : ¬Failed f hd v := by
  intro k
  have ne : u≠v := fun e => by rw [e,ham_refl] at edge; omega
  have too := apart hd h.1 k.1 ne
  omega

theorem third (long : 3≤distance x y) {i j : Fin m} (ne : i≠j)
    (a : x i≠y i) (b : x j≠y j) : ∃ k, k≠i ∧ k≠j ∧ x k≠y k := by
  have b' : flipBit i x j≠y j := by rw [flipBit,if_neg (Ne.symm ne)]; exact b
  have u := closer i a
  have v := closer j b'
  have diff : flipBit j (flipBit i x)≠y :=
    fun e => by rw [e,ham_refl] at v; omega
  obtain ⟨k,d⟩ := differing diff
  have ki : k≠i := by
    intro e
    subst k
    exact d ((if_neg ne : flipBit j (flipBit i x) i=flipBit i x i).trans (change i a))
  have kj : k≠j := by intro e; subst k; exact d (change j b')
  rw [flipBit,if_neg kj,flipBit,if_neg ki] at d
  exact ⟨k,ki,kj,d⟩

theorem forward (f : Statement q (Fin r)) (hd : 1≤d) (long : 3≤distance u v) :
    ∃ i, u i≠v i ∧ ¬Failed f hd (flipBit i u) := by
  obtain ⟨i,j,a,b,ij⟩ := two_edits (a:=u) (b:=v) (by omega)
  by_cases a' : Failed f hd (flipBit i u)
  · by_cases b' : Failed f hd (flipBit j u)
    · have ne : i≠j := fun e => ij (congrArg (fun k => flipBit k u) e)
      obtain ⟨k,ki,kj,diff⟩ := third long ne a b
      exact ⟨k,diff,at_most_two f hd (flip_cost i u) (flip_cost j u) (flip_cost k u)
        ij (flip_apart (Ne.symm kj) _) (flip_apart ki _) a' b'⟩
    exact ⟨j,b,b'⟩
  exact ⟨i,a,a'⟩

#print axioms even_triangle
#print axioms read_edge
#print axioms at_most_two
#print axioms third
#print axioms forward

end Grid.Duo.Middle
