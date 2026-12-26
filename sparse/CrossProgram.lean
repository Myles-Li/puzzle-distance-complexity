-- 从所有小段的累计件数产生一份全局登记表，不需要人为指定任何登记。
import sparse.CrossBounds
namespace RatedLine.Cross
open TimedDrain
variable {h J q H D r p a i t j c b k L N cap m : Nat} {e : Spec} {d X : Dest}
    {s : Strip k L b} {T : Table} {tick : Dest}

def edgeOf (h J : Nat) : Nat → Nat
  | 0 => J
  | q+1 => offset h J q

theorem edgeOf_max (h J q : Nat) : edgeOf h J q≤J := by
  cases q with
  | zero => exact Nat.le_refl _
  | succ q => exact Nat.sub_le _ _

theorem edgeOf_room (large : h+1≤J) (qh : q≤h) :
    edgeOf h J (q+1)+block h J q ≤ edgeOf h J q := by
  cases q with
  | zero => exact offset_end large qh
  | succ i => exact offset_order large (Nat.lt_succ_self i) qh

theorem edgeOf_le (large : h+1≤J) (iq : i≤q) (qh : q≤h+1) :
    edgeOf h J q≤edgeOf h J i := by
  induction q with
  | zero => rw [show i=0 by omega];omega
  | succ q ih =>
    by_cases same : i=q+1
    · rw [same];omega
    have a := edgeOf_room large (show q≤h by omega)
    have b := ih (by omega) (by omega)
    omega

def pulse (tick : Dest) (h J p q : Nat) := tick (p*J + edgeOf h J q)
def zone (tick : Dest) (h J j : Nat) (v : Nat × Nat) :=
  v.2≤h ∧ pulse tick h J v.1 (v.2+1)≤j ∧ j<pulse tick h J v.1 v.2

theorem zone_phase (asc : Asc tick) (z : zone tick h J j (p,q)) :
    tick (p*J)≤j ∧ j<tick ((p+1)*J) := by
  rw [Nat.succ_mul]
  exact ⟨Nat.le_trans (asc _ _ (Nat.le_add_right _ _)) z.2.1,
    Nat.lt_of_lt_of_le z.2.2 (asc _ _ (Nat.add_le_add_left (edgeOf_max h J q) _))⟩

theorem phase_unique (asc : Asc tick)
    (z : tick (p*J)≤j ∧ j<tick ((p+1)*J)) (w : tick (r*J)≤j ∧ j<tick ((r+1)*J)) :
    p=r := by
  by_cases lt : p<r
  · have := asc _ _ (Nat.mul_le_mul_right J (show p+1≤r from lt));omega
  by_cases gt : r<p
  · have := asc _ _ (Nat.mul_le_mul_right J (show r+1≤p from gt));omega
  omega

theorem pulse_le (large : h+1≤J) (asc : Asc tick) (p : Nat) (iq : i≤q) (qh : q≤h+1) :
    pulse tick h J p q ≤ pulse tick h J p i :=
  asc _ _ (Nat.add_le_add_left (edgeOf_le large iq qh) _)

theorem zone_unique (large : h+1≤J) (asc : Asc tick) {v w : Nat × Nat}
    (x : zone tick h J j v) (y : zone tick h J j w) : v=w := by
  obtain ⟨p,q⟩ := v
  obtain ⟨r,u⟩ := w
  have pp := phase_unique asc (zone_phase asc x) (zone_phase asc y)
  subst r
  dsimp [zone] at x y
  by_cases a : q<u
  · have := pulse_le large asc p (show q+1≤u from a) (by omega);omega
  by_cases a : u<q
  · have := pulse_le large asc p (show u+1≤q from a) (by omega);omega
  rw [show u=q by omega]

def beginAt (tick : Dest) (h J p q : Nat) := tick (baseOf h J q p *J + offset h J q)
noncomputable def marker (tick : Dest) (h J j : Nat) :=
  open Classical in
  if z : ∃ v,zone tick h J j v then beginAt tick h J z.choose.1 z.choose.2 else 0

noncomputable def program (X tick : Dest) (T : Table) (h J : Nat) : Spec :=
  ⟨X,fun _ => 0,marker tick h J,fun _ => T⟩

theorem record (large : h+1≤J) (asc : Asc tick) (z : zone tick h J j (p,q)) :
    marker tick h J j = beginAt tick h J p q := by
  have ok : ∃ v,zone tick h J j v := ⟨_,z⟩
  unfold marker
  rw [dif_pos ok,zone_unique large asc ok.choose_spec z]

theorem absent (large : h+1≤J) (asc : Asc tick)
    (low : tick (p*J)≤j) (high : j<pulse tick h J p (h+1)) :
    marker tick h J j=0 := by
  have no : ¬ ∃ v,zone tick h J j v := by
    rintro ⟨⟨r,u⟩,e⟩
    have full := asc _ _ (Nat.add_le_add_left (edgeOf_max h J (h+1)) (p*J))
    have below : j<tick ((p+1)*J) := by rw [Nat.succ_mul];exact Nat.lt_of_lt_of_le high full
    have eq := phase_unique asc ⟨low,below⟩ (zone_phase asc e)
    subst r
    have le := pulse_le large asc p (Nat.succ_le_succ e.1) (Nat.le_refl _)
    exact Nat.not_le_of_gt high (Nat.le_trans le e.2.1)
  rw [marker,dif_neg no]

theorem signup_all (large : h+1≤J) (asc : Asc tick) (qh : q≤h) (p : Nat) :
    Signup (program X tick T h J) T tick h J q p := by
  intro i _ z lt
  have l := asc _ _ (Nat.le_add_right (i*J+offset h J q) z)
  have le : i*J+offset h J q+z+1 ≤ i*J+edgeOf h J q := by
    have := edgeOf_room large qh
    change offset h J q+block h J q≤edgeOf h J q at this
    omega
  have r := asc _ _ le
  have step := asc _ _ (Nat.le_succ (i*J+offset h J q+z))
  dsimp only
  intro j low high
  rw [Nat.add_sub_of_le step] at high
  exact ⟨rfl,record large asc (show zone tick h J j (i,q) from
    ⟨qh,Nat.le_trans l low,Nat.lt_of_lt_of_le high r⟩),rfl⟩

#print axioms signup_all
end RatedLine.Cross
