-- 每条线、每个时段末的全部在途数不随此前时段数增加。末箱用一个固定切口收尾。
import sparse.CrossStock
namespace RatedLine.Cross
open TimedDrain
open SharedLine (Barrier total total_mono total_const total_change zero_total total_reverse gap late transpose)
variable {h J q H D r p a i t j c b k L N cap m : Nat} {e : Spec} {d : Dest}
    {s : Strip k L b} {T : Table} {tick : Dest}

def serviceFee (h H : Nat) := 8*((h+1)*(layers h*(2*H)))
def perLine (k b cap h H : Nat) := k*b + (h+1)*(serviceFee h H*cap)

theorem find_scale (high : H≤2^h) (low : D≤H) (pos : 0<D) :
    ∃ q, q≤h ∧ H≤D*2^q ∧ D*fresh h q≤serviceFee h H := by
  have initial := Nat.le_trans high (Nat.le_mul_of_pos_left _ pos)
  obtain ⟨q,ok,first⟩ := Freight.minimum id (show ∃ q,H≤D*2^q from ⟨_,initial⟩)
  have lim : D*2^q≤2*H := by
    cases q with
    | zero => simp;omega
    | succ q =>
      have small : D*2^q<H := by
        by_cases bad : H≤D*2^q
        · have ne : q+1≤q := first _ bad;omega
        omega
      rw [Nat.pow_succ,←Nat.mul_assoc];omega
  refine ⟨q,first h initial,ok,?_⟩
  unfold fresh serviceFee need
  rw [Nat.mul_left_comm D 8,Nat.mul_left_comm D (h+1),Nat.mul_left_comm D (layers h)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ lim))

theorem first_empty (ok : Intervals e d N L)
    (log : Report s e d tick T N h J p c cap) (endT : t≤N) (kp : 0<k) :
    total t (pending s e d t 0)=0 := by
  refine Eq.trans (total_change _ ?_) (zero_total _)
  intro j jt
  unfold pending
  split
  · rename_i g
    have eq := log.first j (by omega) ⟨kp,g⟩
    have low := log.entry j (by omega) (by omega)
    have high := no_retreat ok endT jt
    rw [due,if_neg (by omega)]
  rfl

theorem last_small (ok : Intervals e d N L)
    (log : Report s e d tick T N h J p c cap) (endT : t≤N) (kp : 0<k) :
    total t (pending s e d t (k-1))≤k*b := by
  have i : k-1<k := by omega
  have low := s.lastOK _ i
  have high := (s.inRange i).2
  have min := s.weak (Nat.zero_le (k-1)) (Nat.le_of_lt i)
  rw [s.head] at min
  have sep := gap_above_barrier ok log.sep
    (show s.left≤s.dest (k-1)-1 by omega) (by omega) t endT
  rw [show k-1+1=k by omega] at low
  have endW := s.width k (Nat.le_refl _)
  have nn := Nat.zero_le (k*b)
  have cut : gap N d (atTime e d) t (s.dest (k-1)-1)≤k*b := by omega
  refine Nat.le_trans ?_ cut
  unfold gap
  refine Nat.le_trans ?_ (prefix_le _ endT)
  apply total_mono
  intro j jt
  unfold pending
  split
  · rename_i g
    have eq := log.last j (by omega) ⟨i,g⟩
    unfold due late
    split <;> split <;> omega
  exact Nat.zero_le _

noncomputable def mass (s : Strip k L b) (e : Spec) (d : Dest) (t : Nat) :=
  total k (fun i => total t (pending s e d t i))

theorem line_bound (ok : Intervals e d N L) (size : Sizes k L b h H J c)
    (log : Report s e d tick T N h J p c cap) (asc : Asc tick) (zero : tick 0=0)
    (endT : tick (p*J)≤N) (kp : 0<k) :
    mass s e d (tick (p*J)) ≤ perLine k b cap h H := by
  let f := fun a => total (tick (p*J)) (pending s e d (tick (p*J)) (k-1-a))
  have start : f 0≤k*b := last_small ok log endT kp
  have good : ∀ a, a<k → a*f a ≤ serviceFee h H*cap := by
    intro a ak
    by_cases missing : a=0
    · rw [missing,Nat.zero_mul];exact Nat.zero_le _
    by_cases same : k-1-a=0
    · dsimp only [f]
      rw [same,first_empty ok log endT kp,Nat.mul_zero];exact Nat.zero_le _
    obtain ⟨q,qh,work,bill⟩ := find_scale size.high (Nat.le_trans (Nat.le_of_lt ak) size.kH) (by omega)
    have start' : H≤(k-(k-1-a+1))*2^q := by rw [show k-(k-1-a+1)=a by omega];exact work
    have bound : f a≤fresh h q*cap := internal ok size log asc zero endT (by omega) (by omega) qh start'
    have z := Nat.mul_le_mul_left a bound
    rw [←Nat.mul_assoc] at z
    exact Nat.le_trans z (Nat.mul_le_mul_right cap bill)
  have sum := harmonic_left f (Nat.le_trans size.kH size.high) _ good start
  unfold mass
  rw [←total_reverse]
  exact sum

#print axioms line_bound
end RatedLine.Cross
