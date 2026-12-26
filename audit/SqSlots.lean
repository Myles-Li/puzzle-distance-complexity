-- SPDX-License-Identifier: MIT
-- 按每个块的独立支撑计费。等和分拆成两个有序三角形，每个三角形至多一项。
import SqTag
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace SquareProjection
open SharedLine CubeGap
open WeightProjection (Bits Binary Pin fixed wire scan fit driven privatePins atSlot packVal rack scan_append scan_rack mem_rack mem_pair val_bound blockAt bit bit_low block_bit Wired slot_signal pack_join pack_fixed )

variable {m r i j k l c d z : Nat} {x : Bits}

private theorem occurs {g : Nat → Nat} (h : total m g≠0) : ∃ i, i<m ∧ g i≠0 := by
  induction m with
  | zero => exact False.elim (h rfl)
  | succ m ih =>
    by_cases e : g m=0
    · have left : total m g≠0 := by
        intro n
        apply h
        rw [total,n,e]
      obtain ⟨i,hi,y⟩ := ih left
      exact ⟨i,by omega,y⟩
    exact ⟨m,Nat.lt_succ_self _,e⟩

private theorem one_charge {g : Nat → Nat}
    (small : ∀ i, i<m → g i≤c)
    (only : ∀ i j, i<m → j<m → g i≠0 → g j≠0 → i=j) :
    total m g≤c := by
  by_cases e : total m g=0
  · rw [e];exact Nat.zero_le _
  obtain ⟨i,hi,y⟩ := occurs e
  refine Nat.le_trans ?_ (Nat.le_of_eq (sum_spot hi c))
  apply total_mono
  intro j hj
  by_cases hit : g j=0
  · rw [hit];exact Nat.zero_le _
  rw [if_pos (only j i hj hi hit y)]
  exact small j hj

private theorem pair_charge {g : Nat → Nat → Nat}
    (small : ∀ i j, i<m → j<m → g i j≤c)
    (only : ∀ i j k l, i<m → j<m → k<m → l<m →
      g i j≠0 → g k l≠0 → i=k ∧ j=l) :
    total m (fun i => total m (g i))≤c := by
  apply one_charge
  · intro i hi
    exact one_charge (fun j hj => small i j hi hj)
      (fun j l hj hl p q => (only i j i l hi hj hi hl p q).2)
  intro i k hi hk x y
  obtain ⟨j,hj,p⟩ := occurs x
  obtain ⟨l,hl,q⟩ := occurs y
  exact (only i j k l hi hj hk hl p q).1

private theorem first_le (hj : j<m) (hl : l<m) (ord : k≤l)
    (eq : f m i + f m j=f m k + f m l) : k≤i := by
  apply Nat.le_of_not_gt
  intro lt
  have hk := Nat.lt_of_le_of_lt ord hl
  have := mark_lt lt hk
  have d : l<j := by
    by_cases g : j<l
    · have := mark_lt g hl;omega
    by_cases e : j=l
    · subst j;omega
    omega
  have hit := gap_unique lt hk d hj (by omega)
  omega

theorem ordered_pair (hj : j<m) (hl : l<m) (o : i≤j) (p : k≤l)
    (eq : f m i + f m j=f m k + f m l) : i=k ∧ j=l := by
  have first : i=k := Nat.le_antisymm (first_le hl hj o eq.symm) (first_le hj hl p eq)
  exact ⟨first,mark_inj hj hl (by rw [←first] at eq;omega)⟩


theorem plus_charge (m r c d z : Nat) (x : Bits) :
    atSlot z x (plusPins m r c d) ≤ c := by
  unfold atSlot plusPins
  rw [scan_rack]
  simp only [scan,fixed,Pin.val,Nat.add_zero]
  apply one_charge
  · intro i _
    split <;> omega
  intro i j hi hj h g
  have u : d+ap m r i=z := by by_cases e : d+ap m r i=z; exact e; simp [e] at h
  have v : d+ap m r j=z := by by_cases e : d+ap m r j=z; exact e; simp [e] at g
  unfold ap at u v
  exact mark_inj hi hj (by omega)

theorem minus_charge (r c d z : Nat) (hx : Binary m x) :
    atSlot z x (minusPins m r c d) ≤ c := by
  unfold atSlot minusPins
  rw [scan_rack]
  simp only [scan,wire,Pin.val,Nat.add_zero]
  apply one_charge
  · intro i hi
    have le := hx i hi
    rcases (show x i=0 ∨ x i=1 by omega) with eq|eq <;> simp [eq] <;> split <;> omega
  intro i j hi hj h g
  have u : d+xp m r i=z := by by_cases e : d+xp m r i=z; exact e; simp [e] at h
  have v : d+xp m r j=z := by by_cases e : d+xp m r j=z; exact e; simp [e] at g
  exact xp_inj (r:=r) hi hj (by omega)


theorem gap_charge (r z : Nat) (hx : Binary m x) :
    atSlot z x (gapPins m r) ≤ 6 := by
  let v := fun i j => if i<j then if cp m r i j=z then 6*x i else 0 else 0
  have eq : atSlot z x (gapPins m r)=total m (fun i => total m (v i)) := by
    unfold atSlot gapPins
    rw [scan_rack]
    apply total_change
    intro i _
    rw [scan_rack]
    apply total_change
    intro j _
    by_cases d : i<j
    · simp [d,scan,v,wire,Pin.val,Nat.mul_comm]
    simp [d,scan,v]
  rw [eq]
  apply pair_charge
  · intro i j hi _
    have := hx i hi
    dsimp only [v]
    repeat' first | omega | split
  intro i j k l _ hj _ hl h g
  have aux (i j : Nat) (e : v i j≠0) : i<j ∧ cp m r i j=z := by
    dsimp only [v] at e
    split at e
    · split at e <;> omega
    omega
  obtain ⟨ij,e⟩ := aux i j h
  obtain ⟨kl,w⟩ := aux k l g
  have := cp_eq (Nat.lt_trans ij hj) r j
  have := cp_eq (Nat.lt_trans kl hl) r l
  exact gap_unique ij hj kl hl (by omega)


theorem square_charge (m r z : Nat) (x : Bits) :
    atSlot z x (pairPins m r) ≤ 6 := by
  let v := fun i j => if H m r+ap m r i+ap m r j=z then 3 else 0
  let a := fun i j => if i≤j then v i j else 0
  let b := fun i j => if j<i then v i j else 0
  have eq : atSlot z x (pairPins m r)=
      total m (fun i => total m (a i))+total m (fun i => total m (b i)) := by
    unfold atSlot pairPins plusPins
    rw [scan_rack,←total_add]
    apply total_change
    intro i _
    rw [scan_rack,←total_add]
    apply total_change
    intro j _
    by_cases e : i≤j
    · simp [a,b,v,e,show ¬j<i by omega,scan,fixed,Pin.val]
    simp [a,b,v,e,show j<i by omega,scan,fixed,Pin.val]
  have hit (i j : Nat) (ne : v i j≠0) : H m r+(S m r+f m i)+(S m r+f m j)=z := by
    by_cases yes : H m r+ap m r i+ap m r j=z
    · exact yes
    simp [v,yes] at ne
  rw [eq]
  refine Nat.add_le_add (show total m (fun i => total m (a i)) ≤ 3 from ?_) (show total m (fun i => total m (b i)) ≤ 3 from ?_)
  · apply pair_charge
    · intro i j _ _
      dsimp only [a,v]
      repeat' first | omega | split
    intro i j k l _ hj _ hl g h
    have ij : i≤j := by by_cases yes : i≤j;exact yes;simp [a,yes] at g
    have kl : k≤l := by by_cases yes : k≤l;exact yes;simp [a,yes] at h
    have := hit i j (by simpa [a,ij] using g)
    have := hit k l (by simpa [a,kl] using h)
    exact ordered_pair hj hl ij kl (by omega)

  apply pair_charge
  · intro i j _ _
    dsimp only [b,v]
    repeat' first | omega | split
  intro i j k l hi _ hk _ g h
  have ij : j<i := by by_cases yes : j<i;exact yes;simp [b,yes] at g
  have kl : l<k := by by_cases yes : l<k;exact yes;simp [b,yes] at h
  have := hit i j (by simpa [b,ij] using g)
  have := hit k l (by simpa [b,kl] using h)
  have f := ordered_pair hi hk (Nat.le_of_lt ij) (Nat.le_of_lt kl) (by omega)
  exact ⟨f.2,f.1⟩

end SquareProjection
#print axioms SquareProjection.square_charge
#print axioms SquareProjection.gap_charge
