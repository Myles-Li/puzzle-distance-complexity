-- 在当期重新登记既有货物。旧槽只要在本期会被调用，期初就已经容纳一件未到达的旧货。
import sparse.RatedLedger
namespace RatedLine.Cross
open TimedDrain
open SharedLine (Spot total total_mono total_add total_mul total_const total_change total_reverse
  zero_total transpose one_sparse swapSlots coord)
open SharedLine.Spot
variable {N L a b c x y s0 m w W t q : Nat} {s : Spec} {d : Dest}
    {S : Rated.Rate} {cheap stock : Nat} {recent exc : Dest}

structure Season (s : Spec) (d : Dest) (S : Rated.Rate)
    (recent exc : Dest) (cheap W a b : Nat) : Prop where
  windows : ∃ w, w≤W ∧ Segments s a b w
  own : ∀ t, a≤t → t<a+b → ∀ q, a≤q → q<a+b → S t q ≤ recent q
  other : ∀ t, a≤t → t<a+b → ∀ q, q<a → S t q ≤ cheap + exc q

theorem past (ord : Ordered s d (a+b)) (qa : q<a) :
    ∀ i, i≤b → ∀ j, Has s d q (a+i) j → ∃ w, Has s d q a w := by
  intro i
  induction i with
  | zero => exact fun _ j h => ⟨j,h⟩
  | succ i ih =>
    intro le j h
    have now : Ordered s d (a+i+1) := fun t ht => ord t (by omega)
    obtain ⟨low,prev⟩ := inverse_slot now (by omega : q<a+i) h.1 h.2.1
    by_cases e : plan s d (a+i) (d q)=some q
    · obtain ⟨_,_,_,_,z,r,u,_⟩ := chosen e
      exact ih (by omega) z ⟨r.1,u,r.2.2⟩
    simp only [swapSlots,if_neg e] at prev
    exact ih (by omega) j ⟨low,prev,h.2.2⟩

noncomputable def seen (s : Spec) (d : Dest) (a q j : Nat) :=
  if pos s d a (slot j)=slot q ∧ d q < d j then 1 else 0
theorem number_seen (s : Spec) (d : Dest) (a : Nat) :
    total a (fun q => total a (seen s d a q))≤inventory s d a := by
  rw [transpose]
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


theorem prior (ord : Ordered s d (a+b))
    (ep : Season s d S recent exc cheap W a b) (q : Nat) (old : q<a) :
    span a b (fun t => S t q * pay s d q t) ≤
      W*(cheap*total a (seen s d a q)+exc q) := by
  obtain ⟨w,le,parts⟩ := ep.windows
  have u := span_le (a:=a) (b:=b) (f:=fun t => S t q * pay s d q t)
    (g:=fun t => (cheap+exc q) * pay s d q t) (by
      intro t lt ht
      exact Nat.mul_le_mul_right _ (ep.other _ lt ht _ old))
  rw [span_mul] at u
  by_cases e : ∃ j, Has s d q a j
  · obtain ⟨j,jt,loc,dest⟩ := e
    have z := Freight.value_below (F:=seen s d a q) j jt
    have hit : seen s d a q j = 1 := if_pos ⟨loc,dest⟩
    rw [hit] at z
    have bound := Nat.mul_le_mul_left cheap z
    rw [Nat.mul_one] at bound
    rw [Nat.mul_comm W]
    exact Nat.le_trans u (Nat.mul_le_mul (Nat.add_le_add_right bound _)
      (Nat.le_trans (segment_pay ord parts q) le))
  have none : span a b (pay s d q)=0 := by
    refine Eq.trans (total_change b ?_) (zero_total b)
    intro i hi
    dsimp only [pay]
    split
    · rename_i h
      obtain ⟨_,_,_,_,j,r,v,_⟩ := chosen h
      exact False.elim (e (past ord old i (by omega) j ⟨r.1,v,r.2.2⟩))
    rfl
  rw [none,Nat.mul_zero] at u
  exact Nat.le_trans u (Nat.zero_le _)

theorem previous_period (ord : Ordered s d (a+b))
    (ep : Season s d S recent exc cheap W a b) :
    total a (fun q => span a b (fun t => S t q * pay s d q t)) ≤
      W*(cheap*inventory s d a + total a exc) := by
  have p := total_mono a (f:=fun q => span a b (fun t => S t q * pay s d q t))
    (g:=fun q => W*(cheap*total a (seen s d a q)+exc q)) (prior ord ep)
  rw [total_mul,total_add,total_mul] at p
  exact Nat.le_trans p (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (number_seen s d a)) _))

theorem this_period (ord : Ordered s d (a+b))
    (ep : Season s d S recent exc cheap W a b) (q : Nat) (qa : a≤q) (qb : q<a+b) :
    span a b (fun t => S t q * pay s d q t) ≤ W*recent q := by
  obtain ⟨w,le,parts⟩ := ep.windows
  have u := span_le (a:=a) (b:=b) (f:=fun t => S t q * pay s d q t)
    (g:=fun t => recent q * pay s d q t) (by
      intro t lt ht
      exact Nat.mul_le_mul_right _ (ep.own _ lt ht _ qa qb))
  rw [span_mul] at u
  rw [Nat.mul_comm W]
  exact Nat.le_trans u (Nat.mul_le_mul_left _ (Nat.le_trans (segment_pay ord parts q) le))


theorem bounded (ord : Ordered s d N) (le : a+b≤N)
    (ep : Season s d S recent exc cheap W a b) :
    span a b (fee s d N S) ≤ (1+W)*span a b recent + W*(cheap*inventory s d a + total N exc) := by
  have sub : Ordered s d (a+b) := fun i hi => ord i (by omega)
  let part := fun q => span a b (fun t => S t q * pay s d q t)
  have fp : span a b (fun t => S t t) ≤ span a b recent :=
    span_le (fun t u v => ep.own _ u v _ u v)
  have late : total (N-(a+b)) (fun i => part (a+b+i)) = 0 := by
    refine Eq.trans (total_change _ ?_) (zero_total _)
    intro i _
    exact charge_later _ (by omega)
  have fresh : span a b part ≤ W*span a b recent := by
    rw [←span_mul]
    exact span_le (this_period sub ep)
  have older := previous_period sub ep
  have extra := prefix_le exc (show a≤N by omega)
  have breakup : total N part = total a part + span a b part := by
    rw [show N=a+b+(N-(a+b)) by omega,prefix_total,late,Nat.add_zero,prefix_total]
    rfl
  have p : span a b (fee s d N S) = span a b (fun t => S t t) + total N part := by
    unfold fee
    rw [span_add,span_flip a b N (fun t q => S t q * pay s d q t)]
  rw [p,breakup,Nat.add_mul,Nat.one_mul]
  change total a part ≤ _ at older
  have lim := Nat.mul_le_mul_left W (Nat.add_le_add_left extra (cheap*inventory s d a))
  omega


inductive Calendar (s : Spec) (d : Dest) (S : Rated.Rate)
    (recent exc : Dest) (cheap W stock : Nat) : Nat → Nat → Prop where
  | nil : Calendar s d S recent exc cheap W stock 0 0
  | next {a b r : Nat} (prev : Calendar s d S recent exc cheap W stock a r)
      (ep : Season s d S recent exc cheap W a b) (limited : inventory s d a≤stock) :
      Calendar s d S recent exc cheap W stock (a+b) (r+1)

def credit (N p cheap W stock : Nat) (recent exc : Dest) :=
  (1+W)*total N recent + p*(W*(cheap*stock+total N exc))

theorem calendar_total (ord : Ordered s d N)
    (c : Calendar s d S recent exc cheap W stock N m) :
    total N (fee s d N S) ≤ credit N m cheap W stock recent exc := by
  suffices ∀ a r, Calendar s d S recent exc cheap W stock a r → a≤N →
      total a (fee s d N S) ≤ (1+W)*total a recent + r*(W*(cheap*stock+total N exc)) by
    exact this N m c (Nat.le_refl _)
  intro a r h
  induction h with
  | nil => intro _;simp [total]
  | @next a b r _ ep cap ih =>
    intro ab
    have before := ih (by omega)
    have bound := bounded ord ab ep
    have lim := Nat.mul_le_mul_left W (Nat.add_le_add_right (Nat.mul_le_mul_left cheap cap)
      (total N exc))
    have e : total (a+b) (fee s d N S)=total a (fee s d N S) + span a b (fee s d N S) :=
      prefix_total _ _ _
    have f : total (a+b) recent=total a recent + span a b recent := prefix_total _ _ _
    rw [e,f,Nat.mul_add (1+W),Nat.succ_mul]
    omega

#print axioms bounded
#print axioms calendar_total
end RatedLine.Cross

