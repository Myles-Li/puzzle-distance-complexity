/- SPDX-License-Identifier: MIT
   由有限清单选取两端共同的停车列。-/
import ManyPark
open ClearRows OptimalSearch
namespace Parking
set_option maxHeartbeats 1800000
variable {T : Type} {n : Int} {s t u : Board T} {z w y : Pos}
variable {v v' h h' : Cost T} {a b : Nat}

variable {q : Int} [DecidableEq T]

-- 允许编号清单重复，结论只覆盖清单中的编号。
theorem assign_partial (xs : List T) (q : Int)
    (dims : ∀ i, 1≤(s i).2 ∧ (s i).2≤n ∧ 1≤(t i).2 ∧ (t i).2≤n)
    (long : ∀ i, 2*(xs.length:Int)+3 ≤ (((s i).2-(t i).2).natAbs:Int)) :
    ∃ p : T → Int,
      (∀ i, i∈xs → 1<p i ∧ p i<n ∧ p i≠q ∧ p i%2=0 ∧ between (s i).2 (t i).2 (p i)) ∧
      (∀ i, i∈xs → ∀ j, j∈xs → j≠i → p j+2≤p i ∨ p i+2≤p j) := by
  induction xs with
  | nil => exact ⟨fun _ => 0,by simp,by simp⟩
  | cons i xs ih =>
    simp only [List.length_cons] at long
    obtain ⟨p,valid,sep⟩ := ih (fun i => by have := long i; omega)
    by_cases dup : i∈xs
    · have incl (j : T) (h : j∈i::xs) : j∈xs := by
        rcases List.mem_cons.mp h with e|r
        · subst j; exact dup
        · exact r
      exact ⟨p,fun j h => valid _ (incl j h),fun j hj l hl => sep j (incl j hj) l (incl l hl)⟩
    · let lo := if (s i).2 ≤ (t i).2 then (s i).2 else (t i).2
      let hi := if (s i).2 ≤ (t i).2 then (t i).2 else (s i).2
      have dim : 1≤lo ∧ hi≤n ∧ 2*((xs.length:Int)+1)+3≤hi-lo := by
        have := dims i; have := long i
        dsimp only [lo,hi]; split <;> omega
      obtain ⟨x,l,r,fresh⟩ := hole (xs.length+1)
          (q/2::xs.map (fun i => p i/2)) (lo/2+1) ((hi-1)/2)
          (by rw [List.length_cons,List.length_map]; omega)
      simp only [List.mem_cons,not_or] at fresh
      have neq (j : T) (hj : j∈xs) : j≠i := by
        intro e; subst j; exact dup hj
      have away (j : T) (hj : j∈xs) : p j+2 ≤ 2*x ∨ 2*x+2 ≤ p j := by
        have even := valid _ hj
        have ne : p j/2 ≠ x := fun ex => fresh.2 (List.mem_map.mpr ⟨j,hj,ex⟩)
        omega
      let f (j : T) := if j=i then 2*x else p j
      have self : f i=2*x := by simp [f]
      have keep (j : T) (hj : j∈xs) : f j=p j := by simp [f,neq j hj]
      refine ⟨f,?_,?_⟩
      · intro j hj
        rcases List.mem_cons.mp hj with e|tail
        · subst j; rw [self]
          refine ⟨by omega,by omega,by omega,by omega,?_⟩
          unfold between; dsimp only [lo] at l; dsimp only [hi] at r
          split at l <;> split at r <;> omega
        · rw [keep _ tail]; exact valid _ tail
      · intro j hj l hl diff
        rcases List.mem_cons.mp hj with e|tail
        · subst j; have old := (List.mem_cons.mp hl).resolve_left diff
          rw [self,keep _ old]; exact away _ old
        · rw [keep _ tail]
          rcases List.mem_cons.mp hl with e|old
          · subst l; rw [self]; exact (away _ tail).symm
          · rw [keep _ old]; exact sep _ tail _ old diff

theorem assign (xs : List T) (cover : ∀ i, i∈xs) (q : Int)
    (left : Proper n s z) (right : Proper n t w)
    (long : ∀ i, 2*(xs.length:Int)+3 ≤ (((s i).2-(t i).2).natAbs:Int)) :
    ∃ p : T → Int, Spots n q p ∧ ∀ i, between (s i).2 (t i).2 (p i) := by
  obtain ⟨p,v,h⟩ := assign_partial (n:=n) xs q (fun i =>
    ⟨(left.labeled i).2.2.1,(left.labeled i).2.2.2,(right.labeled i).2.2⟩) long
  exact ⟨p,⟨fun i => ⟨(v i (cover i)).1,(v i (cover i)).2.1,(v i (cover i)).2.2.1⟩,
    fun i j => h i (cover i) j (cover j)⟩, fun i => (v i (cover i)).2.2.2.2⟩

-- 每组跟踪标签都有长度相同且覆盖其子类型的清单。
theorem enum (labels : List T) :
    ∃ xs : List (Sub labels), xs.length=labels.length ∧ ∀ i, i∈xs := by
  induction labels with
  | nil =>
    refine ⟨[],rfl,?_⟩
    rintro ⟨i,h⟩; simp at h
  | cons i rest ih =>
    obtain ⟨xs,l,all⟩ := ih
    let inc (x : Sub rest) : Sub (i::rest) := ⟨x.val,List.mem_cons_of_mem i x.property⟩
    refine ⟨⟨i,by simp⟩::xs.map inc,by simp [l],?_⟩
    rintro ⟨j,h⟩
    rw [List.mem_cons]
    rcases List.mem_cons.mp h with e|old
    · exact Or.inl (Subtype.eq e)
    · exact Or.inr (List.mem_map.mpr ⟨⟨j,old⟩,all _,rfl⟩)

#print axioms assign
#print axioms enum
end Parking
