-- SPDX-License-Identifier: MIT
-- 把主圈的最后四步单独切出。此前的部分不能触及末段的目的格。
import PayerLoop
open ClearRows
namespace Geo.Payer.Ring
variable {n a k : Nat} {v : XY} (r : Ring n)

def slope (a : Nat) : Nat → Flow
  | 0 => unit
  | k+1 => compose (line (r.loc a (4+k+1)) (r.loc a (4+k))) (slope a k)

theorem split_slope (a k : Nat) :
    compose (r.slope a k) (r.descent a 4)=r.descent a (4+k) := by
  induction k with
  | zero => exact unit_compose _
  | succ k ih =>
    rw [slope,compose_assoc,ih]
    rfl

theorem descend_to_four (ha : a<r.count) (bound : 4+k<r.count) :
    Sound n (r.loc a (4+k)) (r.loc a 4) (r.slope a k) := by
  induction k with
  | zero => exact sound_unit _ _
  | succ k ih =>
    rw [slope]
    apply Sound.join (b:=r.loc a (4+k))
    · exact sound_step (r.fit _ (r.roll_in (i:=4+k) ha (by omega))) (r.loc_edge (i:=4+k) ha bound)
    exact ih (by omega)

theorem slope_off (ha : a<r.count) (bound : 4+k<r.count)
    (skip : ∀ i,4≤i → i<4+k → v≠r.loc a i) :
    r.slope a k v=⟨v,0⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [slope,compose,line_adj (r.loc_edge (i:=4+k) ha bound),if_neg (skip _ (by omega) (by omega))]
    simp [ih (by omega) (fun i h hi => skip i h (by omega))]

def shoulder (a : Nat) := r.slope a (r.count-5)

theorem shoulder_sound (bound : a+5<r.count) :
    Sound n (r.point a) (r.loc a 4) (r.shoulder a) := by
  have ha : a<r.count := by omega
  have snd : Sound n (r.loc a (4+(r.count-5))) (r.loc a 4) (r.shoulder a) :=
    r.descend_to_four (k:=r.count-5) ha (by omega)
  rwa [show 4+(r.count-5)=r.count-1 by omega,loc,r.roll_end ha] at snd

theorem shoulder_off (bound : a+5<r.count) (off : ¬r.Image v) : r.shoulder a v=⟨v,0⟩ := by
  apply r.slope_off (by omega) (by omega)
  intro i _ hi eq
  exact off ⟨_,r.roll_in (a:=a) (i:=i) (by omega) (by omega),eq.symm⟩

theorem shoulder_fixed (bound : a+5<r.count) {m : Nat} (small : m<4) :
    r.shoulder a (r.loc a m)=⟨r.loc a m,0⟩ := by
  apply r.slope_off (by omega) (by omega)
  intro i low hi eq
  have := r.roll_unique (a:=a) (i:=m) (j:=i) (by omega) (by omega) (by omega) eq
  omega

theorem shoulder_cut (bound : a+5<r.count) :
    compose (r.shoulder a) (r.descent a 4)=r.cut (r.point a) := by
  rw [shoulder,split_slope,show 4+(r.count-5)=r.count-1 by omega,cut_eq r (by omega)]

#print axioms shoulder_sound
#print axioms shoulder_off
#print axioms shoulder_fixed
#print axioms shoulder_cut

-- MARKER
end Geo.Payer.Ring
