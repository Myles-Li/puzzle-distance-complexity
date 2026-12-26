-- 静态可检查的有限统计表。既允许规模检查，也允许多层绝对偏差按搬运距离加权。
import sparse.BoardMean
namespace SampleFlux
open Freight SharedLine SlideCore SlideCore.Finishing ExactShift
variable {M n k : Nat} {A : Nat → Board} {B : Board}

structure Cut where
  src : Cell → Bool
  dst : Cell → Bool

def Cut.srcBits (s : Cut) (n : Nat) := fun i => s.src (Freight.square n i)
def Cut.count (s : Cut) (n : Nat) (B : Board) :=
  hits (n*n) (s.srcBits n) (image n s.dst B)
def Cut.u (s : Cut) (n : Nat) := Whole n (fun x => bit (s.src x))
def Cut.v (s : Cut) (n : Nat) := Whole n (fun x => bit (s.dst x))
def Cut.center (s : Cut) (n : Nat) := s.u n * s.v n
def Cut.deviation (s : Cut) (n : Nat) (B : Board) := gap ((n*n)*s.count n B) (s.center n)

theorem Cut.summed (s : Cut) (r : Roster (Regular n) M A) (m : Nat) (p : 0<m)
    (large : (n*n)*s.center n ≤ m*m) :
    total M (fun a => s.deviation n (A a)) ≤ M*m :=
  SampleFlux.deviation (observed r s.dst) (f:=s.srcBits n) (u:=s.u n) rfl p large

inductive Test (n k : Nat) where
  | few (s : Cut) (t : Nat) (p : 0<s.center n) (limit : 3*((n*n)*(t+k))≤s.center n)
  | many (s : Cut) (t : Nat) (p : 0<s.center n) (limit : 4*s.center n≤3*((n*n)*(t+1)))

def Test.fault : Test n k → Board → Nat
  | .few s t _ _, B => left t (s.count n B)
  | .many s t _ _, B => right (t+3*k) (s.count n B)

theorem Test.rare (r : Roster (Regular n) M A) (q : Test n k) :
    2^k*total M (fun a => q.fault (A a)) ≤ M := by
  cases q with
  | few s t p limit =>
    exact excludes_short (observed r s.dst) (f:=s.srcBits n) (u:=s.u n) rfl p t k limit
  | many s t p limit =>
    exact excludes_excess (observed r s.dst) (f:=s.srcBits n) (u:=s.u n) rfl p t k limit

structure Fee (n : Nat) where
  s : Cut
  weight : Nat
  cap : Nat
  pos : 0<cap
  good : (n*n)*s.center n ≤ cap*cap

def Fee.risk (f : Fee n) := f.weight*f.cap
def Fee.due (f : Fee n) (B : Board) := f.weight*f.s.deviation n B

theorem Fee.sum (r : Roster (Regular n) M A) (f : Fee n) :
    total M (fun a => f.due (A a)) ≤ M*f.risk := by
  unfold due risk
  rw [total_mul,Nat.mul_left_comm M]
  exact Nat.mul_le_mul_left _ (f.s.summed r _ f.pos f.good)

structure Trials (n k : Nat) where
  checks : Nat
  test : Nat → Test n k
  regions : Nat
  fee : Nat → Fee n
  limit : Nat

def Trials.alerts (t : Trials n k) (B : Board) :=
  total t.checks (fun i => (t.test i).fault B)
def Trials.bill (t : Trials n k) (B : Board) :=
  total t.regions (fun i => (t.fee i).due B)
def Trials.risk (t : Trials n k) :=
  total t.regions (fun i => (t.fee i).risk)

def Trials.valid (t : Trials n k) (B : Board) := t.alerts B=0 ∧ t.bill B ≤ t.limit
instance (t : Trials n k) (B : Board) : Decidable (t.valid B) := by
  unfold Trials.valid;infer_instance

def Trials.bad (t : Trials n k) (B : Board) := if t.valid B then 0 else 1

theorem Trials.average (t : Trials n k) (r : Roster (Regular n) M A) :
    total M (fun a => t.bill (A a)) ≤ M*t.risk := by
  unfold bill risk
  rw [transpose M t.regions (fun a i => (t.fee i).due (A a)),←total_mul]
  apply total_mono
  intro i _
  exact Fee.sum r (t.fee i)

theorem Trials.union (t : Trials n k) (r : Roster (Regular n) M A) :
    2^k*total M (fun a => t.alerts (A a)) ≤ M*t.checks := by
  unfold alerts
  rw [transpose M t.checks (fun a i => (t.test i).fault (A a)),←total_mul,
    Nat.mul_comm M t.checks,←total_const t.checks M]
  apply total_mono
  intro i _
  exact Test.rare r (t.test i)

theorem Trials.missed (t : Trials n k) (r : Roster (Regular n) M A)
    (factor : Nat) (count : factor*t.checks ≤ 2^k) (budget : factor*t.risk ≤ t.limit) :
    factor * total M (fun a => t.bad (A a)) ≤ 2*M := by
  let d := fun B => if t.limit < t.bill B then 1 else 0
  have x : total M (fun a => t.bad (A a)) ≤
      total M (fun a => t.alerts (A a) + d (A a)) := by
    apply total_mono
    intro i _
    dsimp only [bad,d,valid]
    split <;> split <;> omega
  rw [total_add] at x
  have a : factor * total M (fun i => t.alerts (A i)) ≤ M := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (show 0<2 by omega) (n:=k))
    rw [Nat.mul_left_comm _ factor]
    refine Nat.le_trans (Nat.mul_le_mul_left factor (t.union r)) ?_
    rw [Nat.mul_left_comm factor M,Nat.mul_comm (2^k)]
    exact Nat.mul_le_mul_left M count
  have pay : (t.limit+1)*total M (fun i => d (A i)) ≤ M*t.risk := by
    rw [←total_mul]
    refine Nat.le_trans (total_mono _ ?_) (t.average r)
    intro i _
    dsimp only [d]
    split <;> simp <;> omega
  have b : factor*total M (fun i => d (A i)) ≤ M := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<t.limit+1 by omega)
    rw [Nat.mul_left_comm _ factor]
    refine Nat.le_trans (Nat.mul_le_mul_left factor pay) ?_
    rw [Nat.mul_left_comm factor M,Nat.mul_comm (t.limit+1)]
    exact Nat.mul_le_mul_left M (by omega)
  refine Nat.le_trans (Nat.mul_le_mul_left factor x) ?_
  rw [Nat.mul_add,Nat.two_mul]
  exact Nat.add_le_add a b

#print axioms Trials.missed
end SampleFlux
