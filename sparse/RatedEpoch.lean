-- 跨时段的贵调用只能动用期首库存。旧槽腔内尚能继续走的牌必定是旧期的牌。
import sparse.RatedSlot
namespace RatedLine
open SharedLine (Spot Position Pull Anchored coord swapSlots unswap same_coord
  rot unrot undo_rot redo_rot Injects finite_inj total total_mono total_add Step line_bound
  zero_total one_sparse transpose one_cell)
open SharedLine.Spot TimedDrain

variable {s : Spec} {d : Dest} {a b t q i j N L : Nat}

def Has (s : Spec) (d : Dest) (q t j : Nat) :=
  j<t ∧ pos s d t (slot j)=slot q ∧ d q < d j

def Later (s : Spec) (a b : Nat) := ∀ t, a ≤ t → t < a+b → a ≤ s.lo t

theorem old_stock (h : Ordered s d (a+b)) (late : Later s a b) (qa : q<a) :
    ∀ m, m ≤ b → ∀ j, Has s d q (a+m) j →
      Has s d q a j ∧ total m (fun t => pay s d q (a+t)) = 0 := by
  intro m
  induction m with
  | zero => intro _ j u; exact ⟨u,rfl⟩
  | succ m ih =>
    intro hm j u
    rw [show a+(m+1)=a+m+1 by omega] at u
    have ord : Ordered s d (a+m+1) := fun i hi => h i (by omega)
    obtain ⟨old,prev⟩ := inverse_slot ord (by omega) u.1 u.2.1
    by_cases e : plan s d (a+m) (d q) = some q
    · obtain ⟨_,_,_,_,z,activeZ,spot,_,strict⟩ := chosen e
      have zz : Has s d q (a+m) z := ⟨activeZ.1,spot,activeZ.2.2⟩
      have za := (ih (by omega) _ zz).1.1
      simp only [swapSlots,e,if_true] at prev
      have r := strict j ⟨old,by rw [prev];rfl,u.2.2⟩ prev
      have bound := late (a+m) (by omega) (by omega)
      have no : ¬(s.lo (a+m) ≤ z ∧ z < s.hi (a+m)) := by omega
      simp only [score,grade,if_pos u.2.2,if_pos activeZ.2.2,if_neg no] at r
      split at r <;> omega
    · simp only [swapSlots,if_neg e] at prev
      obtain ⟨r,paid⟩ := ih (by omega) j ⟨old,prev,u.2.2⟩
      exact ⟨r,by rw [total,paid,pay,if_neg e]⟩

theorem bill_old (h : Ordered s d (a+b)) (late : Later s a b) (qa : q<a) :
    total b (fun t => pay s d q (a+t)) ≤ 1 ∧
    (0 < total b (fun t => pay s d q (a+t)) → ∃ j, Has s d q a j) := by
  suffices ∀ m, m ≤ b → total m (fun t => pay s d q (a+t)) ≤ 1 ∧
      (0 < total m (fun t => pay s d q (a+t)) → ∃ j, Has s d q a j)
      from this b (Nat.le_refl _)
  intro m
  induction m with
  | zero => intro _; simp [total]
  | succ m ih =>
    intro hm
    by_cases e : plan s d (a+m) (d q) = some q
    · obtain ⟨_,_,_,_,z,activeZ,spot,_⟩ := chosen e
      have zz : Has s d q (a+m) z := ⟨activeZ.1,spot,activeZ.2.2⟩
      obtain ⟨ready,no⟩ := old_stock h late qa m (by omega) z zz
      rw [total,no,pay,if_pos e]
      exact ⟨by omega,fun _ => ⟨z,ready⟩⟩
    · rw [total,pay,if_neg e,Nat.add_zero]
      exact ih (by omega)

noncomputable def due (s : Spec) (d : Dest) (a j : Nat) :=
  if atTime s d a j < d j then 1 else 0
noncomputable def inventory (s : Spec) (d : Dest) (a : Nat) := total a (due s d a)
noncomputable def bill (s : Spec) (d : Dest) (a b q : Nat) :=
  total b (fun t => pay s d q (a+t))

theorem epoch_fee (h : Ordered s d (a+b)) (late : Later s a b) :
    total a (bill s d a b) ≤ inventory s d a := by
  let seen := fun q j => if pos s d a (slot j)=slot q ∧ d q < d j then 1 else 0
  have bound : ∀ q, q<a → bill s d a b q ≤ total a (seen q) := by
    intro q qa
    have u := bill_old h late qa
    by_cases p : 0 < bill s d a b q
    · obtain ⟨j,jt,loc,dest⟩ := u.2 p
      have z := Freight.value_below (F:=seen q) j jt
      have hit : seen q j = 1 := if_pos ⟨loc,dest⟩
      rw [hit] at z
      exact Nat.le_trans u.1 z
    · omega
  have u := total_mono a bound
  rw [transpose] at u
  refine Nat.le_trans u ?_
  apply total_mono
  intro j _
  by_cases q : atTime s d a j < d j
  · rw [due,if_pos q]
    apply one_sparse
    · intro i _;dsimp only [seen];split <;> omega
    intro i k _ _ ei ek
    dsimp only [seen] at ei ek
    split at ei
    · rename_i a1
      split at ek
      · rename_i a2
        exact Spot.slot.inj (a1.1.symm.trans a2.1)
      · omega
    · omega
  rw [due,if_neg q]
  refine Nat.le_trans (m:=total a (fun _ => 0)) ?_ (by rw [zero_total];omega)
  apply total_mono
  intro i _
  dsimp only [seen]
  split
  · rename_i e
    unfold atTime at q
    rw [e.1,coord] at q
    exact False.elim (q e.2)
  · omega

theorem prefix_total (a b : Nat) (f : Nat → Nat) :
    total (a+b) f = total a f + total b (fun i => f (a+i)) := by
  induction b with
  | zero => simp [total]
  | succ b ih =>
    rw [show a+(b+1)=a+b+1 by omega,total,ih]
    rw [show total (b+1) (fun i => f (a+i))=total b (fun i => f (a+i))+f (a+b) from rfl]
    omega

theorem stay (h : Intervals s d N L) (le : a+b≤N) (ja : j<a) :
    atTime s d a j ≤ atTime s d (a+b) j := by
  induction b with
  | zero => exact Nat.le_refl _
  | succ b ih =>
    rw [show a+(b+1)=a+b+1 by omega]
    exact Nat.le_trans (ih (by omega)) ((real_step h).monotone _ (by omega) _ (by omega))

theorem add_inventory (h : Intervals s d N L) (le : a+b≤N) :
    inventory s d (a+b) ≤ inventory s d a +
      total b (fun i => due s d (a+b) (a+i)) := by
  rw [inventory,prefix_total]
  apply Nat.add_le_add_right
  apply total_mono
  intro j ja
  have v := stay h le ja
  unfold due
  split <;> split <;> omega

#print axioms epoch_fee
#print axioms add_inventory
end RatedLine
