-- SPDX-License-Identifier: MIT
-- 在一块未改动的子盘中植入指定排列，对外侧牌和空格保持恒等。
import StairRoute
import PadLogProof
open ClearRows Parking OptimalSearch Belt.Reversed MDPad
open OptimalSearch.Sliding.Hard (Filled advance)
namespace MDStair.Window
set_option maxHeartbeats 1000000
variable {n N : Nat} {A B : Normal N} {X Y : Normal n} {W : Window n N}
  {i : Number n} {j : Number N} {p : Pos}

def plant (W : Window n N) (X : Normal n) (A : Normal N) : Normal N :=
  (fun j => if h : Core n W.o (cell N j) then
    place n W.o (X.1 (index (undo_slot h))) else A.1 j, A.2)

theorem old_plant (W : Window n N) (X : Normal n) (A : Normal N) : W.Copy X (W.plant X A) := by
  intro i
  have h := W.core i
  have e : index (undo_slot h)=i := W.unique _ _ (W.tag h)
  simp only [plant,dif_pos h,e]

theorem new_plant (h : ¬Core n W.o (cell N j)) : (W.plant X A).1 j=A.1 j :=
  dif_neg h

theorem off (ok : Filled N A) (s : W.Fresh A) (j : Number N) (a : ¬Core n W.o (cell N j)) :
    ¬Core n W.o (A.1 j) := by
  intro h
  let i := index (undo_slot h)
  have z : A.1 (W.label i)=A.1 j := by
    rw [s i,W.dest i,index_ok,cancel_back]
  have e := ok.1.unique _ _ z
  apply a
  rw [←e]; exact W.core _

theorem blank_out (ok : Filled N A) (s : W.Fresh A) : ¬Core n W.o A.2 := by
  intro h
  let i := index (undo_slot h)
  exact ok.1.apart (W.label i) (by rw [s i,W.dest i,index_ok,cancel_back])

theorem plant_full (ok : Filled N A) (s : W.Fresh A) (x : Filled n X)
    (b : X.2=corner n) : Filled N (W.plant X A) := by
  have interior (i : Number n) : Core n W.o ((W.plant X A).1 (W.label i)) := by
    rw [W.old_plant X A i]
    exact put_core _ (slot_orig x b i)
  have sep (i : Number n) (j : Number N) (h : ¬Core n W.o (cell N j)) :
      (W.plant X A).1 (W.label i)≠(W.plant X A).1 j := by
    rw [new_plant h]
    intro eq
    apply off ok s j h
    rw [←eq]; exact interior i
  refine ⟨⟨ok.1.blank,?_,?_,?_⟩,?_⟩
  · intro j
    by_cases h : Core n W.o (cell N j)
    · rw [←W.tag h]; exact (W.fit _ (interior _).1).1
    rw [new_plant h]; exact ok.1.labeled _
  · intro j
    by_cases h : Core n W.o (cell N j)
    · rw [←W.tag h]
      intro e
      apply blank_out ok s
      change _=A.2 at e
      rw [←e]; exact interior _
    rw [new_plant h]; exact ok.1.apart _
  · intro i j e
    by_cases h : Core n W.o (cell N i)
    · obtain ⟨u,rfl⟩ : ∃ u, W.label u=i := ⟨_,W.tag h⟩
      by_cases g : Core n W.o (cell N j)
      · obtain ⟨v,rfl⟩ : ∃ v, W.label v=j := ⟨_,W.tag g⟩
        rw [W.old_plant X A u,W.old_plant X A v] at e
        exact congrArg W.label (x.1.unique _ _ (put_inj _ _ e))
      exact (sep _ _ g e).elim
    by_cases g : Core n W.o (cell N j)
    · rw [←W.tag g] at e
      exact (sep _ _ h e.symm).elim
    rw [new_plant h,new_plant g] at e
    exact ok.1.unique _ _ e
  intro p bound ne
  by_cases h : Core n W.o p
  · obtain ⟨i,m⟩ := x.2 _ h.1 (fun g => (undo_slot h).2 (g.trans b))
    exact ⟨W.label i,by rw [W.old_plant X A i,m,cancel_back]⟩
  obtain ⟨j,m⟩ := ok.2 p bound ne
  have out : ¬Core n W.o (cell N j) := by
    intro a
    rw [←W.tag a] at m
    rw [s _] at m
    apply h
    rw [←m]
    exact W.core _
  exact ⟨j,(new_plant out).trans m⟩

theorem plant_short (W : Window n N)
    (a : ∀ i, Geo.weight (rowGoal N) A i≤2) (x : ∀ i, Geo.weight (rowGoal n) X i≤2) :
    ∀ i, Geo.weight (rowGoal N) (W.plant X A) i≤2 := by
  intro j
  unfold Geo.weight
  by_cases h : Core n W.o (cell N j)
  · obtain ⟨i,rfl⟩ : ∃ i, W.label i=j := ⟨_,W.tag h⟩
    rw [W.old_plant X A i]
    change Geo.md (cell N _) _ ≤ _
    rw [dest,dist]; exact x i
  rw [new_plant h]
  exact a _

theorem plant_goal (s : W.Fresh A) : W.plant (rowGoal n) A=A := by
  refine Prod.ext ?_ rfl
  funext j
  by_cases h : Core n W.o (cell N j)
  · obtain ⟨i,rfl⟩ : ∃ i, W.label i=j := ⟨_,W.tag h⟩
    rw [W.old_plant _ _ _,s i,dest]; rfl
  exact new_plant h

theorem plant_score (s : W.Fresh A) (X : Normal n) :
    Geo.score N (W.plant X A)=Geo.score N A+Geo.score n X := by
  let f := Geo.weight (rowGoal N) A
  let g := Geo.weight (rowGoal N) (W.plant X A)
  let v (j : Number N) := g j-f j
  have old (i : Number n) : f (W.label i)=0 := by
    simp [f,Geo.weight,Geo.md,rowGoal,s i]
  have new (j : Number N) (off : ¬Core n W.o (cell N j)) : g j=f j := by
    simp only [f,g,Geo.weight,new_plant off]
  have cost := change_labels (Geo.labels n) (Geo.labels N) W.label W.unique
    (Geo.clean_labels _) (Geo.clean_labels _) (Geo.complete_labels _) v (by
      intro j nz
      by_cases hit : Core n W.o (cell N j)
      · exact ⟨_,Geo.complete_labels _ _,W.tag hit⟩
      exact (nz (by simp [v,new _ hit])).elim)
  have same : (fun i => v (W.label i))=Geo.weight (rowGoal n) X := by
    funext i
    simp only [v,old,Nat.sub_zero]
    simp only [g,Geo.weight,rowGoal,W.old_plant X A i,dest,dist]
  rw [same] at cost
  have add (l : List (Number N)) : total (l.map g)=total (l.map f)+total (l.map v) := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      have h : g j=f j+v j := by
        by_cases hit : Core n W.o (cell N j)
        · obtain ⟨i,rfl⟩ : ∃ i, W.label i=j := ⟨_,W.tag hit⟩
          simp [v,old]
        simp [v,new _ hit]
      simp only [List.map_cons,total]
      omega
  have h := add (Geo.labels N)
  rw [←cost] at h
  exact h

#print axioms plant_full
#print axioms plant_short
#print axioms plant_score
end MDStair.Window

