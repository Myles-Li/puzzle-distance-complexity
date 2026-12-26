-- SPDX-License-Identifier: MIT
-- 保底走法和赋值读写均由显式函数给出。下游判定只接收盘面与普通滑步。
import MDSharp
import MDVScript
import MDGridAreaBoard
import PadSlope
import PadOne
namespace MDFlow.Input.Sharp
open MDCalls MDGrid MDScene MDVisit MDJoin Parking Belt.Reversed OptimalSearch
open OptimalSearch.Sliding.Hard (Filled)
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 2000
variable (cs : Raw)
local instance tapFinal : DecidableEq (T cs) := inferInstance
local instance clockFinal : DecidableEq (C cs) := inferInstance

def supplied : Word := Script.send (net cs) (modes cs) (trace cs)
def write (v : Int → Bool) : Word := Script.send (net cs) (controls cs v) (run cs v)
def read (u : Word) : Int → Bool := Input.read cs (Script.parse (net cs) u)
def solves (u : Word) := MDJoin.Follows (side cs) (start cs) u (rowGoal (side cs))

theorem supplied_ok : solves cs (supplied cs) ∧ (supplied cs).length=budget cs+2 := by
  have a := Script.send_ok (net cs) (Input.backup cs).1
  refine ⟨a.1,?_⟩
  rw [supplied,a.2.1,(Input.backup cs).2,charge]
  rfl

theorem write_ok (h : Three cs) {v} (a : Holds cs v) :
    solves cs (write cs v) ∧ (write cs v).length=budget cs ∧
    ∀ x∈names cs, read cs (write cs v) x=v x := by
  obtain ⟨plan,off⟩ := solution h a
  have q := Script.send_exact (net cs) plan off
  refine ⟨q.1,by rw [charge]; exact q.2,?_⟩
  intro x m
  rw [read,write,Script.parse_send _ plan]
  exact read_controls v x m

theorem read_ok (u : Word) (p : solves cs u) (k : u.length=budget cs) :
    Holds cs (read cs u) := by
  have exactWord : Script.ExactWord (net cs) u :=
    ⟨p,by rw [charge] at k; exact k⟩
  obtain ⟨_,a,b,_⟩ := Script.send_parse _ exactWord
  exact Input.recover (cs:=cs) a b

theorem constant (c : Nat) (h : Three cs) :
    MDPad.Within (MDPad.pad (c/2) (start cs)) c ↔ Sat cs :=
  (MDPad.threshold c (filled cs) (corner_blank cs) (positive cs)).trans (yes_iff cs h)

theorem slope {a b : Nat} (small : a<2*b) (h : Three cs) :
    let t := MDPad.width a b (side cs)
    MDPad.Within (MDPad.pad t (start cs)) (a*(side cs+t)/b) ↔ Sat cs :=
  (MDPad.linear_threshold small (filled cs) (corner_blank cs) (positive cs)).trans (yes_iff cs h)

-- 主命题没有几何证书、外加承诺或附带的最优性判定器。
theorem classification (h : Three cs) :
    side cs≤3672*cs.length+1755 ∧
    Filled (side cs) (start cs) ∧
    (start cs).2=(↑(side cs),↑(side cs)) ∧
    0<budget cs ∧ (∀ i, Geo.weight (rowGoal (side cs)) (start cs) i≤2) ∧
    (28*budget cs≤side cs*side cs ∧ side cs*side cs≤56*budget cs) ∧
    solves cs (supplied cs) ∧ (supplied cs).length=budget cs+2 ∧
    (feasible cs (budget cs) ↔ Sat cs) ∧
    (optimal cs (budget cs) ↔ Sat cs) ∧
    (optimal cs (supplied cs).length ↔ ¬Sat cs) :=
  ⟨(Grid.provision cs h).2.1,filled cs,corner_blank cs,positive cs,short cs,
    input_ratio cs,(supplied_ok cs).1,(supplied_ok cs).2,yes_iff cs h,
    exact_low cs h,by rw [(supplied_ok cs).2]; exact exact_high cs h⟩
#print axioms classification
#print axioms read_ok
#print axioms write_ok
#print axioms constant
#print axioms slope
end MDFlow.Input.Sharp

