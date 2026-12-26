/-
SPDX-License-Identifier: MIT
中央子序列的逆序。若一对标签没有逆序，它们在同一行，并分别落在
中间两个四分区之一内的一对八分区。逐个坏标签只扣 n/8 次，已足够。
-/
import CenterCost
open ClearRows Parking
namespace OptimalSearch.Sliding.Hard
set_option maxHeartbeats 2000000
variable {n p : Nat}

def partner (n : Nat) (c : Int) : Int :=
  let q := (n:Int)/8
  if c≤3*q then 3*q+1 else if c≤4*q then 2*q+1
  else if c≤5*q then 5*q+1 else 4*q+1

def centralCol (n : Nat) (i : Tile n) :=
  decide ((n:Int)/4<i.val.2 ∧ i.val.2≤3*((n:Int)/4))

def nearby (n : Nat) (i j : Tile n) :=
  decide (i.val.1=j.val.1 ∧ partner n i.val.2 ≤ j.val.2 ∧
    j.val.2 < partner n i.val.2 + (n:Int)/8)

theorem tau_exception (h : Size n p) {a b : Int}
    (ne : a≠b) (miss : ¬((a<b ∧ tau n b<tau n a) ∨ (b<a ∧ tau n a<tau n b))) :
    ((n:Int)/4<a ∧ a≤3*((n:Int)/4)) ∧
    partner n a ≤ b ∧ b < partner n a + (n:Int)/8 := by
  have := h.mult
  unfold tau at miss
  dsimp only at miss
  unfold partner
  dsimp only
  repeat' first | split at miss | omega | split

def sourceKey (n : Nat) := keys n true false (start n)
def targetKey (n p : Nat) := keys n true false (goal n p)

theorem between_rows (h : Size n p) {i j : Tile n}
    (hi : i∈core n) (hj : j∈core n) (lt : i.val.1 < j.val.1) :
    sourceKey n i < sourceKey n j ∧ targetKey n p j < targetKey n p i := by
  refine ⟨rank_lt true false i.property.1 j.property.1 lt,?_⟩
  apply rank_lt true false ((goal_ok h).labeled j) ((goal_ok h).labeled i)
  rw [center_data h hi,center_data h hj]
  simp only [mainAxis,↓reduceIte]
  omega

theorem pair_or_gap (h : Size n p) {i j : Tile n}
    (hi : i∈core n) (hj : j∈core n) (ne : i≠j) :
    pairFee (sourceKey n) (targetKey n p) i j=1 ∨
    (centralCol n i=true ∧ nearby n i j=true) := by
  unfold pairFee disagree
  split
  · exact Or.inl rfl
  next miss =>
    right
    have er : i.val.1=j.val.1 := by
      by_cases lt : i.val.1<j.val.1
      · exact False.elim (miss (Or.inl (between_rows h hi hj lt)))
      by_cases gt : j.val.1<i.val.1
      · exact False.elim (miss (Or.inr (between_rows h hj hi gt)))
      omega
    have ec : i.val.2≠j.val.2 := fun e => ne (Subtype.eq (Prod.ext er e))
    have bad : ¬((i.val.2<j.val.2 ∧ tau n j.val.2<tau n i.val.2) ∨
        (j.val.2<i.val.2 ∧ tau n i.val.2<tau n j.val.2)) := by
      simp only [sourceKey,targetKey,keys,center_data h hi,center_data h hj,rank,mainAxis,
        Bool.not_true,Bool.false_eq_true,↓reduceIte,start,er] at miss
      omega
    have eg := tau_exception h ec bad
    simp only [centralCol,nearby,decide_eq_true_eq]
    exact ⟨eg.1,er,eg.2⟩

theorem partner_bound (h : Size n p) (i : Tile n) {l : List (Tile n)} (d : Distinct l) :
    num l (nearby n i) ≤ n/8 := by
  have hn := h.large
  have a := bound_rect (o:=(i.val.1,partner n i.val.2)) (height:=1) (width:=((n/8:Nat):Int))
    (by omega) (by omega) (start_ok (n:=n) (by omega)) l d (nearby n i) (by
      intro j hj
      simp only [nearby,decide_eq_true_eq] at hj
      simp only [rectangle,start]
      omega)
  rw [Int.one_mul] at a
  exact Int.ofNat_le.mp a

theorem row_shortage (h : Size n p) {i : Tile n} {l : List (Tile n)}
    (hi : i∈core n) (fresh : i∉l) (d : Distinct l) (sub : ∀ j, j∈l → j∈core n) :
    l.length ≤ rowFee (sourceKey n) (targetKey n p) i l +
      (if centralCol n i then n/8 else 0) := by
  have count : l.length ≤ rowFee (sourceKey n) (targetKey n p) i l +
      (if centralCol n i then num l (nearby n i) else 0) := by
    clear d
    induction l with
    | nil => exact Nat.zero_le _
    | cons j l ih =>
      have ne : i≠j := fun e => fresh (by simp [e])
      have step := pair_or_gap h hi (sub j (by simp)) ne
      have rest := ih (fun e => fresh (by simp [e])) (fun a ha => sub a (by simp [ha]))
      unfold num at *
      rw [rowFee,List.length_cons,List.filter_cons]
      cases e : centralCol n i <;> cases a : nearby n i j <;>
        simp [e,a] at step rest ⊢ <;> omega
  have cap := partner_bound h i d
  cases e : centralCol n i <;> simp only [e,Bool.false_eq_true,↓reduceIte] at count ⊢ <;> omega

theorem pair_count (h : Size n p) {l : List (Tile n)} (d : Distinct l)
    (sub : ∀ i, i∈l → i∈core n) :
    l.length*l.length ≤ 2*inv (sourceKey n) (targetKey n p) l + l.length +
      2*((n/8)*num l (centralCol n)) := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons i l ih =>
    have head := row_shortage h (sub i (by simp)) d.1 d.2 (fun j hj => sub j (by simp [hj]))
    have tail := ih d.2 (fun j hj => sub j (by simp [hj]))
    unfold num at *
    rw [List.length_cons,inv,Nat.succ_mul,Nat.mul_succ,List.filter_cons]
    cases e : centralCol n i <;>
      simp only [e,Bool.false_eq_true,↓reduceIte,List.length_cons,Nat.mul_succ] at head ⊢ <;> omega

theorem central_quarter (h : Size n p) :
    4*num (core n) (centralCol n) ≤ n*n := by
  have hn := h.large
  have eq := h.mult
  let quarter := fun (i : Tile n) => center n i && centralCol n i
  have bound := bound_rect (o:=((n:Int)/4+1,(n:Int)/4+1)) (height:=((n/2:Nat):Int))
    (width:=((n/2:Nat):Int)) (by omega) (by omega) (start_ok (n:=n) (by omega))
    (core n) (filt_distinct _ (labels_distinct n)) quarter (by
      intro i hi
      simp [quarter,center,centralCol] at hi
      simp only [rectangle,start]
      omega)
  have le : num (core n) (centralCol n) ≤ num (core n) quarter := by
    apply num_le
    intro i hi hc
    simp [quarter,hc,(filt_mem hi).2]
  rw [←Int.ofNat_mul] at bound
  have cap : num (core n) quarter ≤ (n/2)*(n/2) := Int.ofNat_le.mp bound
  have e := show 2*(n/2)=n by omega
  have prod := congrArg (fun m => m*m) e
  dsimp only at prod
  rw [Nat.mul_assoc 2,Nat.mul_left_comm (n/2) 2] at prod
  omega

#print axioms pair_or_gap
#print axioms pair_count
#print axioms central_quarter
end OptimalSearch.Sliding.Hard
