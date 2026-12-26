-- SPDX-License-Identifier: MIT
-- 从主圈起点逆行至第零格再继续至切口后继。此处必须保留暂停时的逐牌坐标。
import PayerBreak
open ClearRows
namespace Geo.Payer.Ring
variable {n : Nat} (r : Ring n) {a j i : Nat} {v : XY}

def initial (a : Nat) := r.descent (r.count-1) a
def remaining (a : Nat) := r.descent a (r.count-1-a)

theorem unroll (hj : j<r.count) : r.loc (r.count-1) j=r.point j := by
  unfold loc roll
  congr 1
  split <;> omega

theorem shifted (ha : a<r.count) (_hj : j≤a) :
    r.loc a (r.count-1-a+j) = r.point j := by
  unfold loc roll
  congr 1
  split <;> omega

theorem initial_sound (ha : a<r.count) :
    Sound n (r.point a) (r.point 0) (r.initial a) := by
  have p := @descended n r (r.count-1) a (by omega) ha
  rwa [r.unroll ha,r.unroll (by omega : 0<r.count)] at p

theorem remaining_sound (ha : a<r.count) :
    Sound n (r.point 0) (r.point (r.next a)) (r.remaining a) := by
  have p := @descended n r a (r.count-1-a) ha (by omega)
  rw [show r.count-1-a=r.count-1-a+0 by omega,r.shifted ha (by omega : 0≤a),
    loc,r.roll_start ha] at p
  exact @p

theorem initial_shift (ha : a<r.count) (hi : i<a) :
    r.initial a (r.point i)=⟨r.point (i+1),1⟩ := by
  have z := r.changed (a:=r.count-1) (by omega) ha hi
  rwa [r.unroll (by omega : i<r.count),r.unroll (by omega : i+1<r.count)] at z

theorem initial_still (ha : a<r.count) (hi : i<r.count) (ne : a≤i) :
    r.initial a (r.point i)=⟨r.point i,0⟩ := by
  apply r.unchanged (by omega) ha
  intro j hj eq
  rw [r.unroll (by omega : j<r.count)] at eq
  have := r.simple _ _ hi (by omega) eq
  omega

theorem initial_free (ha : a<r.count) (miss : ¬r.Image v) : r.initial a v=⟨v,0⟩ := by
  apply r.unchanged (by omega) ha
  intro j hj eq
  rw [r.unroll (by omega : j<r.count)] at eq
  exact miss ⟨j,by omega,eq.symm⟩

theorem resume (ha : a<r.count) (hj : j≤a) :
    compose (r.initial j) (r.remaining a)=r.descent a (r.count-1-a+j) := by
  induction j with
  | zero => exact unit_compose _
  | succ j ih =>
    rw [initial,descent,compose_assoc,← initial,ih (by omega),Nat.add_succ (r.count-1-a) j,descent,
      r.unroll (by omega : j+1<r.count),r.unroll (by omega : j<r.count),
      Nat.add_assoc (r.count-1-a) j 1,r.shifted ha hj,r.shifted ha (Nat.le_of_succ_le hj)]

theorem resume_cut (ha : a<r.count) :
    compose (r.initial a) (r.remaining a)=r.cut (r.point a) := by
  rw [r.resume ha (Nat.le_refl _),show r.count-1-a+a=r.count-1 by omega,r.cut_eq ha]

#print axioms initial_sound
#print axioms initial_shift
#print axioms resume_cut
end Geo.Payer.Ring
