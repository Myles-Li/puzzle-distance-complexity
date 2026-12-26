-- 大盘直接预算与保底求解器的平均费用。五次方清除 12/5 分母。
import sparse.CrossSample
import sparse.CrossRoute
import sparse.CrossLevels
namespace Ticket.Fold.Unit
open SlideCore SharedGrid Freight SharedLine Rated ExactShift
open SampleFlux (Roster opt rawMD readers wins legal_md)
open Ticket.Scale (Est)
variable {n u i j x l M : Nat} {B : Nat → Board} {A : Board} {p : Cell}

def allowance (n u : Nat) := 20000000000000000000000*(u^48*((height n+1)^5))
def backup (u : Nat) := 8*K*u^48
def combined (n u : Nat) := 2*(allowance n u+backup u)
def C := 10^27
def upper (n u : Nat) := 10^23*(u^48*((height n+1)^5))

namespace Big
theorem pay_all (e : Big n u) :
    9000000*((Guide.overhead (panels u e.pos) n (bulk n u) (res u) (pitch n u)
    (packets n u)+4096*u^48)+moveFee n u) ≤ Unit.allowance n u := by
  have m := (e.number 4096).mul (Est.exactPow (height n) 48 e.pos)
  have p := (e.other_bound.add m).add e.move_cost
  have z := (e.number 9000000).mul p
  exact (z.mono (p:=48) (q:=5) (a:=20000000000000000000000)
    (by decide) (by decide) (by decide)).cap

theorem all_runs (e : Big n u) (g : Fixed n u) (A : Board)
    (test : check e g A) (p : Cell) (sol : SlideCore.Solvable n A p) :
    Run n A id p (corner n) (md n A p+Unit.allowance n u) :=
  g.run _ (aligned _) e.levels e.width test e.pay_all sol

theorem backupCost (e : Big n u) (rt : Root n l) :
    K*(n*n*l) ≤ (u*u)*backup u := by
  have lt : l≤2*u^10 := by
    by_cases a : l≤2*u^10
    · exact a
    have r := Nat.mul_le_mul (Nat.le_of_not_ge a) (Nat.le_of_not_ge a)
    rw [Ticket.Scale.square_mul,←Nat.pow_add,show (10:Nat)+10=20 by decide] at r
    have := e.upper;have := rt.1;have := unit 20 e.pos
    omega
  refine Nat.le_trans (Nat.mul_le_mul_left K (Nat.mul_le_mul e.upper2 lt)) (Nat.le_of_eq ?_)
  have pow : u^40*u^10=(u*u)*u^48 := by
    rw [←Nat.pow_two u,←Nat.pow_add,←Nat.pow_add]
  rw [backup,show 8=4*2 by decide]
  have f : 4*u^40*(2*u^10)=4*2*(u^40*u^10) := by ac_rfl
  rw [f,pow];ac_rfl

theorem priced (e : Big n u) : combined n u ≤ Unit.upper n u := by
  have a : Amount u n (Unit.allowance n u) 48 5 20000000000000000000000 :=
    ⟨e.pos,Nat.le_refl _⟩
  have b : Amount u n (backup u) 48 0 (8*K) := Est.easy _ e.pos (Nat.le_refl _)
  have p := (e.number 2).mul (a.add b)
  exact (p.mono (p:=48) (q:=5) (a:=10^23) (by decide) (by decide) (by decide)).cap

#print axioms all_runs
#print axioms priced
end Big

theorem order (e : Big n u) :
    (upper n u)^5 ≤ C^5*(n^12*((n.log2+2)^25)) := by
  have h : upper n u≤C*(u^48*((n.log2+2)^5)) := by
    have le : height n+1≤2*(n.log2+2) := by unfold height;omega
    refine Nat.le_trans (Nat.mul_le_mul_left (10^23)
      (Nat.mul_le_mul_left (u^48) (Nat.pow_le_pow_left le 5))) ?_
    rw [Nat.mul_pow,Nat.mul_left_comm (u^48),←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by unfold C;decide)
  refine Nat.le_trans (Nat.pow_le_pow_left h 5) ?_
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul]
  have w := Nat.pow_le_pow_left e.lo 12
  rw [←Nat.pow_mul] at w
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ w)

#print axioms order
end Ticket.Fold.Unit

