-- 全时段账本。新槽按本期窗口总等级计费，旧槽按期初未到牌数计费。
import sparse.RatedCost
namespace RatedLine
open TimedDrain
open SharedLine (Spot total total_mono total_add total_mul total_const total_change total_reverse
  zero_total transpose one_cell swapSlots)
open SharedLine.Spot
variable {N L a b c x y s0 m w W t q : Nat} {s : Spec} {d : Dest}

def span (a b : Nat) (f : Nat → Nat) := total b (fun i => f (a+i))

theorem span_sum (a b c : Nat) (f : Nat → Nat) :
    span a (b+c) f = span a b f + span (a+b) c f := by
  unfold span
  rw [prefix_total]
  simp only [Nat.add_assoc]

theorem span_add (a b : Nat) (f g : Nat → Nat) :
    span a b (fun i => f i + g i) = span a b f + span a b g := by
  unfold span
  rw [total_add]

theorem span_mul (a b k : Nat) (f : Nat → Nat) :
    span a b (fun i => k*f i) = k*span a b f := by
  unfold span
  rw [total_mul]

theorem span_flip (a b N : Nat) (f : Nat → Nat → Nat) :
    span a b (fun t => total N (f t)) = total N (fun q => span a b (fun t => f t q)) :=
  transpose b N (fun i => f (a+i))

theorem span_le {f g : Nat → Nat} (h : ∀ i, a ≤ i → i < a+b → f i ≤ g i) :
    span a b f ≤ span a b g := total_mono b (fun i z => h (a+i) (by omega) (by omega))

-- 允许窗口长短不同。每个固定范围的窗口只收一次最高等级上界。
inductive Segments (s : Spec) : Nat → Nat → Nat → Prop where
  | nil (a : Nat) : Segments s a 0 0
  | next {a b c h k l r : Nat} {u : Table}
      (earlier : Segments s a b h) (w : Window s l r (a+b) c u)
      (bound : ∀ i, 2+(u i).length ≤ k) :
      Segments s a (b+c) (h+k)

theorem segment_pay (ord : Ordered s d (a+b)) (parts : Segments s a b w) (q : Nat) :
    span a b (pay s d q) ≤ w := by
  induction parts with
  | nil => exact Nat.le_refl _
  | @next b c h k l r u _ w bd ih =>
    rw [span_sum]
    have old := ih (fun i hi => ord i (by omega))
    have new : span (a+b) c (pay s d q) ≤ 2+(u (d q)).length :=
      window_fee (fun i hi => ord i (by omega)) w q
    exact Nat.add_le_add old (Nat.le_trans new (bd _))

noncomputable def fee (s : Spec) (d : Dest) (N : Nat) (S : Rated.Rate) (t : Nat) :=
  S t t + total N (fun q => S t q * pay s d q t)

structure Epoch (s : Spec) (d : Dest) (S : Rated.Rate)
    (recent exc : Dest) (cheap W stock a b : Nat) : Prop where
  windows : ∃ w, w≤W ∧ Segments s a b w
  later : Later s a b
  own : ∀ t, a≤t → t<a+b → ∀ q, a≤q → q<a+b → S t q ≤ recent q
  other : ∀ t, a≤t → t<a+b → ∀ q, q<a → S t q ≤ cheap + exc q
  remains : span a b (due s d (a+b)) ≤ stock

variable {S : Rated.Rate} {cheap stock : Nat} {recent exc : Dest}

theorem charge_old (ord : Ordered s d (a+b))
    (ep : Epoch s d S recent exc cheap W stock a b) (q : Nat) (old : q<a) :
    span a b (fun t => S t q * pay s d q t)
      ≤ cheap*bill s d a b q + exc q := by
  have h := (bill_old ord ep.later old).1
  have u := span_le (a:=a) (b:=b) (f:=fun t => S t q * pay s d q t)
    (g:=fun t => (cheap+exc q) * pay s d q t) (by
      intro t lt ht
      exact Nat.mul_le_mul_right _ (ep.other _ lt ht _ old))
  rw [span_mul,Nat.add_mul] at u
  have small := Nat.mul_le_mul_left (exc q) h
  rw [Nat.mul_one] at small
  exact Nat.le_trans u (Nat.add_le_add_left small _)

theorem charge_new (ord : Ordered s d (a+b))
    (ep : Epoch s d S recent exc cheap W stock a b) (q : Nat) (qa : a≤q) (qb : q<a+b) :
    span a b (fun t => S t q * pay s d q t) ≤ W*recent q := by
  obtain ⟨w,le,parts⟩ := ep.windows
  have u := span_le (a:=a) (b:=b) (f:=fun t => S t q * pay s d q t)
    (g:=fun t => recent q * pay s d q t) (by
      intro t lt ht
      exact Nat.mul_le_mul_right _ (ep.own _ lt ht _ qa qb))
  rw [span_mul] at u
  rw [Nat.mul_comm W]
  exact Nat.le_trans u (Nat.mul_le_mul_left _ (Nat.le_trans (segment_pay ord parts q) le))

theorem charge_later (q : Nat) (qb : a+b≤q) :
    span a b (fun t => S t q * pay s d q t)=0 := by
  refine Eq.trans (total_change b ?_) (zero_total b)
  intro i hi
  have ne : plan s d (a+i) (d q) ≠ some q := by
    intro eq
    have := (pull_legal eq).2.2.1
    omega
  simp [pay,ne]

theorem all_old (ord : Ordered s d (a+b))
    (ep : Epoch s d S recent exc cheap W stock a b) :
    total a (fun q => span a b (fun t => S t q * pay s d q t)) ≤
      cheap*inventory s d a + total a exc := by
  have p := total_mono a (f:=fun q => span a b (fun t => S t q * pay s d q t))
    (g:=fun q => cheap*bill s d a b q + exc q) (charge_old ord ep)
  rw [total_add,total_mul] at p
  exact Nat.le_trans p (Nat.add_le_add_right (Nat.mul_le_mul_left cheap (epoch_fee ord ep.later)) _)

theorem prefix_le (f : Dest) (h : a≤N) : total a f ≤ total N f := by
  rw [show N=a+(N-a) by omega, prefix_total]
  exact Nat.le_add_right _ _

theorem epoch_bound (ord : Ordered s d N) (le : a+b≤N)
    (ep : Epoch s d S recent exc cheap W stock a b) :
    span a b (fee s d N S) ≤ (1+W)*span a b recent + cheap*inventory s d a + total N exc := by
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
    exact span_le (charge_new sub ep)
  have older := all_old sub ep
  have extra := prefix_le exc (show a≤N by omega)
  have breakup : total N part = total a part + span a b part := by
    rw [show N=a+b+(N-(a+b)) by omega,prefix_total,late,Nat.add_zero,prefix_total]
    rfl
  have p : span a b (fee s d N S) = span a b (fun t => S t t) + total N part := by
    unfold fee
    rw [span_add,span_flip a b N (fun t q => S t q * pay s d q t)]
  rw [p,breakup,Nat.add_mul,Nat.one_mul]
  change total a part ≤ _ at older
  omega

#print axioms epoch_bound
end RatedLine
