-- SPDX-License-Identifier: MIT
import GridChanges

/-!
三元多数之外必有严格下降邻点。因而严格局部极小点恰好为
所有重复码字，且其中只有隐藏串对应的码字达到全局最小。
-/
namespace Grid.Valley
open PuzzleLogic SwitchCost Physical
variable {m n : Nat}

theorem edit {w y : Bits n} (ne : w ≠ y) :
    ∃ u, distance w u = 1 ∧ distance u y + 1 = distance w y := by
  have diff : ∃ i, w i ≠ y i := by
    apply Classical.byContradiction
    intro no
    exact ne (funext (fun i => Classical.byContradiction (fun h => no ⟨i,h⟩)))
  obtain ⟨i,diff⟩ := diff
  let u := fun j => if j=i then y i else w j
  have only (j : Fin n) (t : miss w u j = true) : j=i := by
    by_cases eq : j=i
    · exact eq
    simp [miss,u,eq] at t
  have edge : distance w u = 1 :=
    Nat.le_antisymm (unique_count _ (fun j k a b => (only _ a).trans (only _ b).symm))
      (ham_at w u (i:=i) (by simpa [u] using diff))
  refine ⟨u,edge,?_⟩
  rw [← edge]
  unfold distance count
  rw [← total_add]
  apply congrArg (total n)
  funext j
  by_cases eq : j=i
  · subst j; simp [miss,u]
  simp [miss,u,eq]

theorem ceiling (x t : Bits m) (w : Bits (TripleSize m)) :
    value t w ≤ distance w (copies x) + penalty t x := by
  unfold value noise
  by_cases e : decode w = x
  · rw [e]
    exact Nat.le_refl _
  have cost := nearest w x
  have expensive : distance (decode w) x ≠ 0 := fun eq => e (ham_zero.mp eq)
  unfold noise at cost
  unfold penalty
  split <;> split <;> omega

theorem below_one (t : Bits m) (w v : Bits (TripleSize m)) :
    value t w ≤ distance w v + value t v := by
  have cheap := ceiling (decode v) t w
  have tri := triangle w v (copies (decode v))
  unfold value noise at *
  omega

theorem improve (t : Bits m) (w : Bits (TripleSize m)) (bad : w ≠ copies (decode w)) :
    ∃ u, distance w u = 1 ∧ value t u + 1 = value t w := by
  obtain ⟨u,step,eq⟩ := edit bad
  have cheap := ceiling (decode w) t u
  have ne := below_one t w u
  refine ⟨u,step,?_⟩
  unfold value noise at *
  omega

def Pit (t : Bits m) (w : Bits (TripleSize m)) :=
  ∀ u, distance w u = 1 → value t w < value t u

theorem pits (t : Bits m) (w : Bits (TripleSize m)) :
    Pit t w ↔ ∃ x, w = copies x := by
  constructor
  · intro h
    refine ⟨decode w,?_⟩
    apply Classical.byContradiction
    intro wrong
    obtain ⟨u,step,smaller⟩ := improve t w wrong
    have := h u step
    omega
  rintro ⟨x,rfl⟩ u step
  obtain ⟨d,p⟩ := one_error step
  rw [value,value,d,p,noise_copies,decode_copies]
  omega

theorem false_pits (t : Bits m) (w : Bits (TripleSize m)) :
    Pit t w ∧ value t w ≠ 0 ↔ ∃ x, x ≠ t ∧ w = copies x := by
  rw [pits,Ne,unique]
  constructor
  · rintro ⟨⟨x,rfl⟩,ne⟩
    exact ⟨x,fun e => ne (congrArg copies e),rfl⟩
  rintro ⟨x,ne,rfl⟩
  exact ⟨⟨x,rfl⟩,fun e => ne (copies_one _ _ e)⟩

#print axioms edit
#print axioms improve
#print axioms pits
#print axioms false_pits

theorem outside (t : Bits m) : Number (fun x => x ≠ t) (2^m-1) := by
  obtain ⟨k,xs,⟨simple,all⟩,rfl⟩ := bitsHaveNumber (fun x => x ≠ t)
  have list : Lists (fun _ => True) (t::xs) := by
    refine ⟨⟨fun mem => ((all t).mp mem) rfl,simple⟩,?_⟩
    intro x
    rw [List.mem_cons,all]
    exact ⟨fun _ => trivial,fun _ => Classical.em _⟩
  have length := Number.unique (show Number (fun _ => True) (t::xs).length from
    ⟨_,list,rfl⟩) (show Number _ (2^m) from ⟨_,words_list m,words_size m⟩)
  rw [List.length_cons] at length
  exact ⟨xs,⟨simple,all⟩,by omega⟩

theorem traps (t : Bits m) :
    Number (fun w => Pit t w ∧ value t w ≠ 0) (2^m-1) := by
  obtain ⟨xs,⟨simple,all⟩,len⟩ := outside t
  refine ⟨xs.map copies,⟨simple.map copies copies_one,?_⟩,by rw [List.length_map,len]⟩
  intro w
  dsimp only
  rw [List.mem_map,false_pits]
  exact ⟨fun ⟨x,h,e⟩ => ⟨x,(all x).mp h,e.symm⟩,
    fun ⟨x,h,e⟩ => ⟨x,(all x).mpr h,e.symm⟩⟩

#print axioms traps

end Grid.Valley
