-- 实槽等级的势能。清理标记不变的窗口内，一个槽每次被调用就严格降一级。
import sparse.RatedLine
namespace RatedLine
open SharedLine (Spot Position Pull Anchored coord swapSlots unswap same_coord
  rot unrot undo_rot redo_rot Injects finite_inj total total_mono total_add Step line_bound)
open SharedLine.Spot TimedDrain

variable {s : Spec} {d : Dest} {lo hi a b t q i j N L : Nat} {u : Table}

def used (d : Dest) (P : Position) (t q : Nat) :=
  ∃ j, j < t ∧ P (slot j)=slot q ∧ d q < d j

noncomputable def heat (d : Dest) (P : Position) (t q lo hi : Nat) (u : Table) := by
  let _ := Classical.propDecidable (used d P t q)
  exact if h : used d P t q then grade d u lo hi (d q) h.choose else 0

theorem heat_read {P : Position} (inj : Injects P) (hj : j<t)
    (loc : P (slot j)=slot q) (dest : d q < d j) :
    heat d P t q lo hi u = grade d u lo hi (d q) j := by
  let _ := Classical.propDecidable (used d P t q)
  have h : used d P t q := ⟨j,hj,loc,dest⟩
  have eq := inj _ _ (h.choose_spec.2.1.trans loc.symm)
  rw [heat,dif_pos h,Spot.slot.inj eq]

theorem heat_max (P : Position) :
    heat d P t q lo hi u ≤ 2+(u (d q)).length := by
  dsimp only [heat]
  split
  · rename_i h
    have := points_le (d h.choose) (u (d q))
    unfold grade
    split
    · split <;> omega
    · omega
  · omega

noncomputable def pay (s : Spec) (d : Dest) (q t : Nat) :=
  if plan s d t (d q)=some q then 1 else 0

theorem inverse_slot (ord : Ordered s d (t+1)) (qt : q<t) (jt : j<t+1)
    (loc : pos s d (t+1) (slot j) = slot q) :
    j < t ∧ pos s d t (slot j) = swapSlots d (plan s d t) (slot q) := by
  have j0 : j<t := by
    by_cases r : j=t
    · subst j;rw [inserted] at loc;contradiction
    omega
  rw [advance] at loc
  have e := congrArg (unrot t (s t) (d t)) loc
  rw [undo_rot (ord t (by omega))] at e
  simp only [unrot,if_neg (show q ≠ t from by omega)] at e
  have prev := congrArg (swapSlots d (plan s d t)) e
  have a : Anchored d (plan s d t) := aligned s d _ _
  simp only [staged,unswap a] at prev
  exact ⟨j0,prev⟩

theorem untouched (ord : Ordered s d (t+1)) (qt : q<t)
    (no : plan s d t (d q) ≠ some q) :
    heat d (pos s d (t+1)) (t+1) q lo hi u ≤ heat d (pos s d t) t q lo hi u := by
  let _ := Classical.propDecidable (used d (pos s d (t+1)) (t+1) q)
  by_cases h : used d (pos s d (t+1)) (t+1) q
  · obtain ⟨j,jt,loc,dest⟩ := h
    obtain ⟨old,prev⟩ := inverse_slot ord qt jt loc
    simp only [swapSlots,if_neg no] at prev
    rw [heat_read (pos_inj ord) jt loc dest,
      heat_read (pos_inj (show Ordered s d t from fun i l => ord i (by omega))) old prev dest]
    exact Nat.le_refl _
  · unfold heat
    split
    · contradiction
    · exact Nat.zero_le _

theorem colder (ord : Ordered s d (t+1)) (e : plan s d t (d q)=some q)
    (l : s.lo t=lo) (h : s.hi t=hi) (m : s.tags t=u) :
    heat d (pos s d (t+1)) (t+1) q lo hi u < heat d (pos s d t) t q lo hi u := by
  obtain ⟨_,_,qt,_,j,hj,loc,_,strict⟩ := chosen e
  rw [heat_read (pos_inj (show Ordered s d t from fun i w => ord i (by omega))) hj.1 loc hj.2.2]
  let _ := Classical.propDecidable (used d (pos s d (t+1)) (t+1) q)
  by_cases r : used d (pos s d (t+1)) (t+1) q
  · obtain ⟨p,pt,posp,dest⟩ := r
    obtain ⟨old,prev⟩ := inverse_slot ord qt pt posp
    simp only [swapSlots,e,if_true] at prev
    have c := strict p ⟨old,by rw [prev];rfl,dest⟩ prev
    unfold score at c
    rw [l,h,m] at c
    rw [heat_read (pos_inj ord) pt posp dest]
    exact c
  · rw [heat,dif_neg r]
    unfold grade
    rw [if_pos hj.2.2]
    split <;> omega

noncomputable def balance (s : Spec) (d : Dest) (lo hi : Nat) (u : Table) (q t : Nat) :=
  if q<t then heat d (pos s d t) t q lo hi u else 2+(u (d q)).length

theorem balance_max (s : Spec) (d : Dest) (lo hi : Nat) (u : Table) (q t : Nat) :
    balance s d lo hi u q t ≤ 2+(u (d q)).length := by
  unfold balance;split
  · exact heat_max _
  · exact Nat.le_refl _

theorem paid (ord : Ordered s d (t+1))
    (l : s.lo t=lo) (h : s.hi t=hi) (m : s.tags t=u) (q : Nat) :
    pay s d q t + balance s d lo hi u q (t+1) ≤ balance s d lo hi u q t := by
  by_cases e : plan s d t (d q) = some q
  · have qt := (pull_legal e).2.2.1
    have r := colder ord e l h m
    rw [pay,if_pos e,balance,if_pos (by omega : q<t+1),balance,if_pos qt]
    omega
  rw [pay,if_neg e,Nat.zero_add]
  by_cases p : q<t
  · rw [balance,if_pos (by omega : q<t+1),balance,if_pos p]
    exact untouched ord p e
  · conv => rhs;rw [balance,if_neg p]
    exact balance_max _ _ _ _ _ _ _

theorem window_fee (ord : Ordered s d (a+b)) (w : Window s lo hi a b u) (q : Nat) :
    total b (fun i => pay s d q (a+i)) ≤ 2+(u (d q)).length := by
  have bound : ∀ t, t ≤ b →
      total t (fun i => pay s d q (a+i)) + balance s d lo hi u q (a+t)
        ≤ balance s d lo hi u q a := by
    intro t
    induction t with
    | zero => intro _; simp [total]
    | succ t ih =>
      intro ht
      obtain ⟨l,h,m⟩ := w (a+t) (by omega) (by omega)
      have p := paid (show Ordered s d (a+t+1) from fun i hi => ord i (by omega)) l h m q
      have prev := ih (by omega)
      rw [total,show a+(t+1)=a+t+1 by omega]
      omega
  have p := bound b (Nat.le_refl _)
  have v := balance_max s d lo hi u q a
  omega

#print axioms window_fee
end RatedLine
