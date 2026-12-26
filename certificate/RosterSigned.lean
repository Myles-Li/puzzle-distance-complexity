-- SPDX-License-Identifier: MIT
-- 单牌表数量下界。坐标是从一开始的（行，列），位移方向按数字牌而非空格计。
import RosterEnds
open ClearRows Parking OptimalSearch OptimalSearch.Sliding OptimalSearch.Sliding.Hard Belt.Reversed
namespace Geo.Roster
open Wind Drift
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {n k r m L : Nat} {a b c t p q : XY} {x y : Normal n}

variable {i : Number n} {s t : View n [i]} {z : Face n} {E : List (Number n)}

-- 公共整数尺度为 k；每张表对所有竖步收一。横步的基础费用为每次向右推指定牌收 2k，
-- 再加空格列坐标的变化量。因此可出现负边，但环路费用非负。
def fee (k : Nat) (i : Number n) (z : Face n) : Int :=
  if z.1.2 then 1 else
    (if z.1.1=some i ∧ z.2=true then 2*(k:Int) else 0)-sign z.2

def offer (k : Nat) (i : Number n) : Offer n := ⟨[i],fee k i⟩

-- 空格一旦离开底行，或者所选牌不再停在第一列的上部，就取得一单位额外下界。
def idleSpot (s : View n [i]) :=
  s.2.1=n ∧ track true s i≠n ∧ track false s i=1
def token (s : View n [i]) : Int :=
  if s.2.1=n ∧ track true s i≠n ∧ track false s i=1 then 0 else 1

theorem token_cost (step : ruleD n [i] s z t) :
    token t-token s≤if z.1.2 then 1 else 0 := by
  cases axis : z.1.2 with
  | true => change token t-token s≤1; unfold token; split <;> split <;> decide
  | false =>
    by_cases start : idleSpot s
    · have h : s.2.1=t.2.1 := by
        have e := step.1.2.2.2.2.1
        rw [axis] at e
        simpa [vertical] using e.symm
      have away : z.1.1≠some i := by
        intro hit
        have inside : i∈[i] := by simp
        have move : s.1 ⟨i,inside⟩=t.2 := (step.1.2.2.2.2.2.2 _).mpr hit
        have same : track true s i=t.2.1 := by simp [track,inside,move,mainAxis]
        exact start.2.1 (same.trans (h.symm.trans start.1))
      have keep (d : Bool) : track d t i=track d s i := by
        have e := tracked step i d
        rw [if_neg away] at e
        omega
      simp [token,keep,←h,start.1,start.2.1,start.2.2]
    change ¬(s.2.1=n ∧ track true s i≠n ∧ track false s i=1) at start
    unfold token
    rw [if_neg start]
    split <;> decide

def value (k : Nat) (s : View n [i]) := 2*(k:Int)*track false s i+s.2.2+token s

theorem local_fee (step : ruleD n [i] s z t) :
    value k t-value k s ≤ fee k i z := by
  have pay := token_cost step
  have col : s.2.2-t.2.2=if z.1.2=false then sign z.2 else 0 := by
    rw [step.2,step.1.2.2.2.2.1]
    exact Wind.adjacent step.1.2.2.1 false
  have move := tracked step i false
  change track false t i-track false s i=if z.1.1=some i then s.2.2-t.2.2 else 0 at move
  have h := congrArg (fun a => 2*(k:Int)*a) move
  dsimp only at h
  rw [Int.mul_sub,col] at h
  unfold value
  cases d : z.1.2 <;> cases a : z.2 <;> by_cases same : z.1.1=some i <;>
    simp [fee,d,a,sign,same,Int.mul_neg] at col h pay ⊢ <;> omega

theorem cost_bound {l : List (Face n)} (p : Charged (ruleD n [i]) s l t) :
    value k t-value k s ≤ tot (fee k i) l := by
  induction p with
  | root => simp [tot]
  | snoc _ e ih =>
    have h := local_fee (k:=k) e
    rw [add_tot,tot,tot]
    omega

theorem price_floor (big : 2≤n) (fit : k<n) (ends : Ends k E) (mem : i∈E)
    {l} (path : Road (board n k) [i] l) :
    ((k*(2*(n-1))+1:Nat):Int) ≤ tot (fee k i) l := by
  obtain ⟨_,hi,atN,atOne⟩ := at_end ends mem
  have start : token (project [i] (board n k))=0 := by
    have eq : (board n k).2=((n:Int),(n:Int)) := rfl
    simp [token,track,mainAxis,project,atOne,eq,show (home i).1≠n by omega]
  have finish : token (project [i] (rowGoal n))=1 := by
    have eq : (rowGoal n).1 i=home i := rfl
    simp [token,track,mainAxis,project,eq,atN,show (n:Int)≠1 by omega]
  have left : track false (project [i] (board n k)) i=1 := by
    simp [track,mainAxis,project,atOne]
  have right : track false (project [i] (rowGoal n)) i=n := by
    simp [track,mainAxis,project];exact atN
  have h := cost_bound (k:=k) path
  have scale : ((k*(2*(n-1))+1:Nat):Int)=2*(k:Int)*(n:Int)-2*k+1 := by
    have aux : ((n-1:Nat):Int)=(n:Int)-1 := by omega
    rw [Int.ofNat_add,Int.ofNat_mul,Int.ofNat_mul,aux,←Int.mul_assoc,Int.mul_comm (k:Int),Int.mul_sub,Int.mul_one]
    rfl
  simp only [value,start,finish,left,right,Int.mul_one] at h
  rw [scale]
  change 2*(k:Int)*(n:Int)+(n:Int)+1-(2*(k:Int)+(n:Int)+0)≤_ at h
  omega

#print axioms local_fee
#print axioms price_floor
end Geo.Roster
