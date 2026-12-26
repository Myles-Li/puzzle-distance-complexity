/-
SPDX-License-Identifier: MIT
同一起点的每条严格下降路径都保留全部上方单开口行。于是即便任意平局，
只要不接受估价上升的滑步，就不能到达目标。
-/
import BasinBonus
open ClearRows Parking OptimalSearch Belt.Reversed Geo.Nest OptimalSearch.Sliding.Hard
namespace Geo.Basin
set_option maxHeartbeats 1100000
variable {n m k b q : Nat} {S x y : Normal n} {i : Number n} {r : Int} {t : Flow}

def guard (n m : Nat) (x : Normal n) (i : Number n) :=
  ((rowGoal n).1 i)=(1,1) ∧
  ∀ r : Int, 2≤r → r≤m → gate n x r ∧ held n x r i

theorem at_start (size : 5≤n) (fit : m<n) (safe : Protected ((m:Int)+1) t) (z : XY) :
    ∃ i, guard n m (evalBoard n m t z) i := by
  have full := goal_full (n:=n) (by omega)
  have inside : InBoard n (1,1) := by simp [InBoard]; omega
  obtain ⟨i,hi⟩ := full.2 (1,1) inside (by simp [rowGoal]; omega)
  refine ⟨i,hi,?_⟩
  intro r lo high
  have base : spin m ((rowGoal n).1 i)=((m:Int)+1,1) := by rw [hi]; simp [spin]
  have below : (m:Int)+1≤((evalBoard n m t z).1 i).1 := by
    change (m:Int)+1≤(t (spin m ((rowGoal n).1 i))).pos.1
    rw [base]
    exact safe.2 _ (Int.le_refl _)
  have heldNow : held n (evalBoard n m t z) r i := by
    unfold held
    rw [hi]
    simp only
    exact ⟨by omega,Or.inl (by omega)⟩
  refine ⟨gate_iff.mpr ⟨lo,by omega,?_,i,heldNow⟩,heldNow⟩
  intro j row col
  change (t (spin m ((rowGoal n).1 j))).pos=(rowGoal n).1 j
  have fix : spin m ((rowGoal n).1 j)=(rowGoal n).1 j := by
    unfold spin
    rw [if_neg (by omega),if_neg (by omega)]
  rw [fix,safe.1 _ (by omega)]

theorem guard.persists (a : guard n m S i) (p : Falls n S k x) : guard n m x i := by
  induction p with
  | start => exact a
  | @move _ x y _ e down ih =>
    refine ⟨a.1,?_⟩
    intro r lo hi
    obtain ⟨old,before⟩ := ih.2 r lo hi
    have new := remains e down old
    exact ⟨new,still_held e old.2.1 old.2.2.1 new.2.2.1 before⟩

theorem guard.score_lower (a : guard n m x i) (size : 2≤m) :
    m-1≤score n x := by
  have heldNow := (a.2 m (by omega) (Int.le_refl _)).2
  unfold held at heldNow
  have one := sum_subset (weight (rowGoal n) x) (a:=[i]) (b:=labels n) ⟨by simp,trivial⟩
    (fun j _ => complete_labels n j)
  rw [List.map_cons,total,List.map_nil,total,Nat.add_zero] at one
  apply Nat.le_trans _ one
  simp only [weight,md,a.1]
  omega

theorem guard.bonus_lower (a : guard n m x i) (fit : m<n) :
    score n x+2*(m-1)≤bonus n x := by
  have h : m-1≤across n x (n-2) :=
    counted (fun j lo hi => (a.2 j lo (by omega)).1) (by omega)
  unfold bonus
  omega


theorem no_flat (e : RealEdge n x y) :
    score n x=score n y+1 ∨ score n y=score n x+1 := by
  obtain ⟨ok,_,near,move,i,hit⟩ := e
  have land : y.1 i=x.2 := by rw [move]; simp [scatter,hit]
  have same (j : Number n) (ne : j≠i) :
      weight (rowGoal n) x j = weight (rowGoal n) y j := by
    have away : x.1 j≠y.2 := fun h => ne (ok.unique _ _ (h.trans hit.symm))
    unfold weight
    rw [move]
    simp [scatter,away]
  have eq := Belt.transfer (weight (rowGoal n) x) (weight (rowGoal n) y)
    (labels n) (clean_labels n) i (complete_labels n i) same
  have changed : weight (rowGoal n) x i=weight (rowGoal n) y i+1 ∨
      weight (rowGoal n) y i=weight (rowGoal n) x i+1 := by
    unfold weight md
    rw [land,hit]
    unfold Adj at near
    omega
  unfold score manhattan
  omega

def rest (n : Nat) (x : Normal n) := ∀ y, RealEdge n x y → score n y=score n x+1

theorem maximal (endp : ∀ y, RealEdge n x y → score n x≤score n y) : rest n x := by
  intro y e
  have := endp _ e
  rcases no_flat e with a|b
  · omega
  exact b

theorem Falls.extend (p : Falls n S k x) :
    ∃ y j, Falls n S (k+j) y ∧ rest n y := by
  suffices bounded : ∀ b x k, Falls n S k x → score n x≤b →
      ∃ y j, Falls n S (k+j) y ∧ rest n y by
    exact bounded _ x k p (Nat.le_refl _)
  intro b
  induction b with
  | zero =>
    intro x k q h
    exact ⟨x,0,q,maximal (fun _ _ => by omega)⟩
  | succ b ih =>
    intro x k q h
    by_cases stop : rest n x
    · exact ⟨x,0,q,stop⟩
    obtain ⟨z,bad⟩ := Classical.not_forall.mp stop
    have step : RealEdge n x z := by
      by_cases a : RealEdge n x z
      · exact a
      exact False.elim (bad (fun e => False.elim (a e)))
    have fall := (no_flat step).resolve_right (fun rise => bad (fun _ => rise))
    obtain ⟨y,j,run,last⟩ := ih z (k+1) (.move q step fall) (by omega)
    exact ⟨y,j+1,by rw [show k+(j+1)=k+1+j by omega]; exact run,last⟩

def Stuck (n R : Nat) (S : Normal n) :=
  ∀ x k, Falls n S k x →
    x≠rowGoal n ∧ R≤score n x ∧ score n x+2*R≤bonus n x ∧
    (∀ d, Walk (RealEdge n) x d (rowGoal n) → score n x+2*R≤d) ∧
    (∀ y, RealEdge n x y → score n y≤score n x → score n x=score n y+1) ∧
    ∃ y j, Falls n S (k+j) y ∧ rest n y

theorem guard.stuck (a : guard n m S i) (size : 2≤m) (fit : m<n) : Stuck n (m-1) S := by
  intro x k p
  have state := a.persists p
  have paid := state.bonus_lower fit
  have low := state.score_lower size
  refine ⟨?_,low,paid,fun _ path => Nat.le_trans paid (bonus_low path),?_,p.extend⟩
  · intro solved
    rw [solved,zero_score] at low
    omega
  intro y e gain
  rcases no_flat e with fall|rise
  · exact fall
  omega

#print axioms guard.stuck
#print axioms no_flat
end Geo.Basin
