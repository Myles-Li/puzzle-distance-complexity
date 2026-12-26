-- SPDX-License-Identifier: MIT
-- 旧子盘外的轨迹原样重放，子盘上的局部解在门口原路插入。
import StairPlant
open ClearRows Parking OptimalSearch Belt.Reversed MDPad
open OptimalSearch.Sliding.Hard (Filled advance)
namespace MDStair.Window
set_option maxHeartbeats 1100000
variable {n N : Nat} {A B C : Normal N} {X Y : Normal n} {W : Window n N}
  {u v : List Pos} {p : Pos}

theorem pass (s : W.Fresh A) (a : Filled N A) (tr : Track A u B)
    (clear : ∀ q, q∈u → ¬Core n W.o q) (x : Filled n X) (b : X.2=corner n) :
    W.Fresh B ∧ Track (W.plant X A) u (W.plant X B) := by
  induction tr with
  | nil => exact ⟨s,.nil _⟩
  | @cons A B C w e _ ih =>
    have z := clear B.2 (List.Mem.head _)
    have miss (i : Number n) : A.1 (W.label i)≠B.2 := by
      rw [s i]
      intro h
      apply z; rw [←h]
      exact W.core _
    have stay : W.Fresh B := by
      intro i
      rw [e.2.2.2.1,scatter,if_neg (miss i),s i]
    obtain ⟨final,tail⟩ := ih stay (advance a e) (fun q m => clear q (List.mem_cons_of_mem _ m))
    have step : RealEdge N (W.plant X A) (W.plant X B) := by
      refine ⟨(plant_full a s x b).1,e.2.1,e.2.2.1,?_,?_⟩
      · funext j
        change (W.plant X B).1 j=if (W.plant X A).1 j=B.2 then A.2 else (W.plant X A).1 j
        by_cases h : Core n W.o (cell N j)
        · obtain ⟨i,rfl⟩ : ∃ i, W.label i=j := ⟨_,W.tag h⟩
          have ne : place n W.o (X.1 i)≠B.2 := by
            intro eq; apply z; rw [←eq]
            exact put_core _ (slot_orig x b _)
          rw [W.old_plant X A i,W.old_plant X B i,if_neg ne]
        rw [new_plant h,new_plant h,e.2.2.2.1]
        rfl
      obtain ⟨j,hit⟩ := e.2.2.2.2
      have out : ¬Core n W.o (cell N j) := by
        intro h
        rw [←W.tag h] at hit
        exact miss _ hit
      exact ⟨j,(new_plant out).trans hit⟩
    exact ⟨final,Track.cons (B:=W.plant X B) step tail⟩

theorem carry (s : W.Copy X A) (b : A.2=place n W.o X.2) (a : Filled N A)
    (w : Track X u Y) : ∃ B : Normal N,
    Track A (u.map (place n W.o)) B ∧ W.Copy Y B ∧ B.2=place n W.o Y.2 ∧
    ∀ j, ¬Core n W.o (cell N j) → B.1 j=A.1 j := by
  induction w generalizing A with
  | nil => exact ⟨A,.nil _,s,b,by intro _ _; rfl⟩
  | @cons X Y Z l e _ ih =>
    let D : Normal N := (scatter A.1 A.2 (place n W.o Y.2),place n W.o Y.2)
    obtain ⟨i,hit⟩ := e.2.2.2.2
    have lifted : A.1 (W.label i)=D.2 := by rw [s i,hit]
    have edge : RealEdge N A D :=
      ⟨a.1,(W.fit _ (put_old _ e.2.1)).1,
        by rw [b]; exact put_adj _ _ e.2.2.1,rfl,_,lifted⟩
    have next : W.Copy Y D := by
      intro j
      by_cases eq : X.1 j=Y.2
      · simp [D,scatter,s j,b,e.2.2.2.1,eq]
      have ne : place n W.o (X.1 j)≠place n W.o Y.2 := mt (put_inj n W.o) eq
      simp [D,scatter,s j,e.2.2.2.1,eq,ne]
    obtain ⟨B,tr,c,h,g⟩ := ih next rfl (advance a edge)
    refine ⟨B,.cons edge tr,c,h,?_⟩
    intro j f
    have ne : j≠W.label i := by
      intro eq; apply f; rw [eq]; exact W.core _
    exact (g _ f).trans (log_still edge lifted ne)

theorem at_gate (s : W.Fresh A) (a : Filled N A) (here : A.2=W.o)
    (x : Filled n X) (b : X.2=corner n) (w : Track X u (rowGoal n)) :
    Track (W.plant X A) (u.map (place n W.o)) A := by
  have pos : (W.plant X A).2=place n W.o X.2 := by
    rw [b,put_corner]
    exact here
  obtain ⟨B,tr,c,h,g⟩ := carry (W.old_plant X A) pos (plant_full a s x b) w
  have endpos : B.2=A.2 := by
    rw [h,here]; exact put_corner _ _
  have final : B=A := by
    refine Prod.ext ?_ endpos
    funext j
    by_cases p : Core n W.o (cell N j)
    · obtain ⟨i,rfl⟩ : ∃ i, W.label i=j := ⟨_,W.tag p⟩
      rw [c i,s i,dest]; rfl
    exact (g _ p).trans (new_plant p)
  rw [final] at tr
  exact tr

theorem old_path (q : Track X u Y) (p : Pos) (m : p∈u) : InBoard n p := by
  induction q with
  | nil => contradiction
  | cons e _ ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact e.2.1
    exact ih m

theorem mem {α : Type} {p : α} {u v : List α} : p∈u++v ↔ p∈u ∨ p∈v := by
  induction u with
  | nil => simp
  | cons a u ih => simp only [List.cons_append,List.mem_cons,ih,or_assoc]

theorem graft (s : W.Fresh A) (a : Filled N A) (p : Track A u C) (hit : W.o∈u)
    (clear : ∀ q, q∈u → ¬Core n W.o q) (x : Filled n X) (b : X.2=corner n)
    (sol : Track X v (rowGoal n)) :
    ∃ w, Track (W.plant X A) w C ∧ w.length=u.length+v.length ∧
         (∀ z, z∈u → z∈w) ∧ ∀ z, z∈w → z∈u ∨ Old n W.o z := by
  obtain ⟨l,r,B,rfl,first,now,last⟩ := p.cut hit
  obtain ⟨f,y⟩ := pass s a first (fun q m => clear q (mem.mpr (Or.inl m))) x b
  have middle := at_gate f (first.full a) now x b sol
  refine ⟨_,y.join (middle.join last),?_,?_,?_⟩
  · rw [List.length_append,List.length_append,List.length_append,List.length_map]; omega
  · intro z m
    simp only [mem] at m ⊢
    exact m.elim Or.inl (fun h => Or.inr (Or.inr h))
  intro z m
  simp only [mem] at m ⊢
  rcases m with a|b|c
  · exact Or.inl (Or.inl a)
  · obtain ⟨v,m,rfl⟩ := List.mem_map.mp b
    exact Or.inr (put_old _ (old_path sol _ m))
  exact Or.inl (Or.inr c)

#print axioms pass
#print axioms at_gate
#print axioms graft
end MDStair.Window

