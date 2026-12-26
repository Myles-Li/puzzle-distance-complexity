/-
SPDX-License-Identifier: MIT
若列出对合每个二循环的一端，就能精确计数换位数。
将这个事实作用到纵向置换，以及逐行反转和四分区对换。
-/
import Factors
open ClearRows Parking
namespace OptimalSearch.Sliding.Hard
set_option maxHeartbeats 1200000
variable {n p : Nat} {z : Pos} {F : Pos → Pos} {l : List Pos}

def pairs (F : Pos → Pos) : List Pos → Pos → Pos
  | [] => id
  | a::xs => fun z => swap a (F a) (pairs F xs z)

theorem pairs_fixed (a : Pos) (outside : a∉l) (other : ∀ i, i∈l → F i≠a) :
    pairs F l a=a := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have x : a≠i := fun e => outside (by simp [e])
    have y := Ne.symm (other i (by simp))
    have rest := ih (fun h => outside (by simp [h])) (fun j hj => other j (by simp [hj]))
    simp [pairs,rest,swap,x,y]

theorem pairs_spec (d : Distinct l)
    (apart : ∀ i, i∈l → F i∉l) (inv : ∀ i, i∈l → F (F i)=i) :
    ∀ i, i∈l → pairs F l i=F i ∧ pairs F l (F i)=i := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ne (i j) (hi : i∈a::l) (hj : j∈a::l) : F i≠j :=
      fun e => apart i hi (e.symm ▸ hj)
    have inj (i j) (hi : i∈a::l) (hj : j∈a::l) (e : F i=F j) : i=j := by
      have := congrArg F e
      rwa [inv _ hi,inv _ hj] at this
    have mem : a∈a::l := by simp
    have sub (i) (hi : i∈l) : i∈a::l := List.mem_cons_of_mem a hi
    have tail := ih d.2 (fun i hi h => apart i (sub _ hi) (sub _ h))
      (fun i hi => inv i (sub _ hi))
    intro i hi
    rcases List.mem_cons.mp hi with e|rest
    · subst i
      have x := pairs_fixed a d.1 (fun j hj => ne j a (sub _ hj) mem)
      have y := pairs_fixed (F a) (l:=l) (fun h => apart a mem (sub _ h))
        (F:=F) (fun j hj e => d.1 (inj j a (sub _ hj) mem e ▸ hj))
      simp [pairs,x,y,swap,ne a a mem mem]
    · have x : i≠a := fun e => d.1 (e ▸ rest)
      have y : F i≠F a := fun e => x (inj _ _ hi mem e)
      have z := ne i a hi mem
      have u := Ne.symm (ne a i mem hi)
      obtain ⟨one,two⟩ := tail i rest
      simp [pairs,one,two,swap,x,y,z,u]

theorem pairs_word (inside : ∀ i, i∈l → InBoard n i)
    (target : ∀ i, i∈l → InBoard n (F i)) (apart : ∀ i, i∈l → F i∉l) :
    Word n l.length (pairs F l) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    have mem : a∈a::l := by simp
    have sub (i) (hi : i∈l) : i∈a::l := List.mem_cons_of_mem a hi
    have tail := ih (fun i hi => inside i (sub _ hi)) (fun i hi => target i (sub _ hi))
      (fun i hi h => apart i (sub _ hi) (sub _ h))
    exact tail.push (inside _ mem) (target _ mem) (fun e => apart a mem (by rw [←e]; exact mem))

theorem even_invol (d : Distinct l) (par : l.length%2=0)
    (inside : ∀ i, i∈l → InBoard n i)
    (closed : ∀ i, InBoard n i → InBoard n (F i))
    (inv : ∀ i, InBoard n i → F (F i)=i)
    (apart : ∀ i, i∈l → F i∉l)
    (cover : ∀ i, InBoard n i → i∉l → F i∉l → F i=i) : Even n F := by
  refine ⟨l.length,_,pairs_word inside (fun i hi => closed i (inside i hi)) apart,par,?_⟩
  have act := pairs_spec d apart (fun i hi => inv i (inside i hi))
  intro i hi
  by_cases a : i∈l
  · exact (act i a).1
  by_cases b : F i∈l
  · have second := (act _ b).2
    rwa [inv _ hi] at second
  have other (j) (hj : j∈l) (e : F j=i) : False := by
    have := congrArg F e
    rw [inv j (inside j hj)] at this
    exact b (this ▸ hj)
  exact (pairs_fixed i a other).trans (cover i hi a b).symm

def verticalMap (n : Nat) (z : Pos) := (sigma n z.1,z.2)

theorem even_vertical (h : Size n p) : Even n (verticalMap n) := by
  have hm := h.mult
  have inside (i) (hi : i∈grid 1 1 n (n/2)) : InBoard n i := by
    have := grid_mem.mp hi
    unfold InBoard; omega
  apply even_invol (grid_distinct 1 1 n (n/2)) _ inside
  · intro i hi
    have r := (sigma_spec h ⟨hi.1,hi.2.1⟩).1
    exact ⟨r.1,r.2,hi.2.2⟩
  · intro i hi
    simp [verticalMap,(sigma_spec h ⟨hi.1,hi.2.1⟩).2.1]
  · intro i hi
    have ok := inside _ hi
    have side := (sigma_spec h ⟨ok.1,ok.2.1⟩).2.2
    rw [grid_mem] at hi ⊢
    simp only [verticalMap]
    omega
  · intro i hi a b
    have sp := sigma_spec h ⟨hi.1,hi.2.1⟩
    simp only [grid_mem,verticalMap] at a b
    unfold InBoard at hi
    exfalso; omega
  · rw [grid_size,Nat.mul_mod]
    have e : n%2=0 := by omega
    simp [e]

def line (r : Int) (u : Int → Int) (z : Pos) : Pos :=
  if z.1=r then (r,u z.2) else z

theorem even_line {u : Int → Int} {r : Int} (hr : 1≤r ∧ r≤n) (w : Nat)
    (size : w≤n) (par : w%2=0)
    (rule : ∀ c : Int, 1≤c ∧ c≤n →
      (1≤u c ∧ u c≤n) ∧ u (u c)=c ∧
      (c≤w → (w:Int)<u c) ∧ ((w:Int)<c → (w:Int)<u c → u c=c)) :
    Even n (line r u) := by
  have inside (i) (hi : i∈grid r 1 w 1) : InBoard n i := by
    have := grid_mem.mp hi
    unfold InBoard; omega
  apply even_invol (grid_distinct r 1 w 1) _ inside
  · intro i hi
    unfold line; split
    · exact ⟨hr.1,hr.2,(rule _ hi.2.2).1⟩
    · exact hi
  · intro i hi
    have inv := (rule _ hi.2.2).2.1
    by_cases e : i.1=r
    · subst r; simp [line,inv]
    · simp [line,e]
  · intro i hi
    have sp := (rule _ (inside _ hi).2.2).2.2.1
    rw [grid_mem] at hi ⊢
    have e : i.1=r := by omega
    have := sp (by omega)
    simp only [line,e,↓reduceIte]
    omega
  · intro i hi a b
    have sp := rule _ hi.2.2
    rw [grid_mem] at a b
    by_cases e : i.1=r
    · simp only [line,e,↓reduceIte] at b ⊢
      have col := hi.2.2
      exact Prod.ext e.symm (sp.2.2.2 (by omega) (by omega))
    · simp [line,e]
  · simpa [grid_size] using par

#print axioms even_invol
#print axioms even_vertical
#print axioms even_line
end OptimalSearch.Sliding.Hard
