-- SPDX-License-Identifier: MIT
-- 给定一组独立的三文字公式，把不可满足式的总数编为半个曼哈顿超额。
import MDFinal
import StairFinish
namespace MDFlow.Input
open ClearRows Parking OptimalSearch Belt.Reversed MDPad MDStair
open OptimalSearch.Sliding.Hard (Filled)
set_option maxHeartbeats 2400000
set_option maxRecDepth 4200
variable {k : Nat}

structure Batch (k : Nat) where
  forms : Fin k → Raw
  cap : Nat
  pos : 1≤k
  three : ∀ i, Three (forms i)
  bounded : ∀ i, (forms i).length≤cap

-- 真值只用于陈述等式，不参与拼图构造。
noncomputable def lost (f : Raw) : Bool :=
  @ite Bool (Sat f) (Classical.propDecidable _) false true

theorem lost_true {f : Raw} : lost f=true ↔ ¬Sat f := by
  by_cases h : Sat f <;> simp [lost,h]

theorem lost_false {f : Raw} : lost f=false ↔ Sat f := by
  by_cases h : Sat f <;> simp [lost,h]

namespace Batch
variable (B : Batch k)
def size (i : Fin k) := Sharp.side (B.forms i)
def step := 3672*B.cap+1755+4*k+8
def side := span k B.step
def group : Puzzles B.size := fun i => Sharp.start (B.forms i)
theorem pos_size (i) : 0<B.size i := (Sharp.real (B.forms i)).pos
theorem far (i) : B.size i+4*k+8≤B.step := by
  have q := (Sharp.reduction (B.forms i) (B.three i)).2.1
  have m := B.bounded i
  unfold size step
  omega

def board : Normal B.side :=
  (make B.size B.step B.pos B.pos_size B.far).board B.group
def M := Geo.score B.side B.board
def optimal (d : Nat) := Exact (RealEdge B.side) B.board (rowGoal B.side) d
noncomputable def errors := cost (fun i => lost (B.forms i))
theorem legal : Legal B.group :=
  ⟨fun i => Sharp.filled (B.forms i),fun i => Sharp.corner_blank (B.forms i),fun i => Sharp.short (B.forms i)⟩


-- 把单式的代价直接写成预算加二倍错误位，避免规约整张盘。
private theorem choose_budget (P : Nat → Prop) (m : Nat) (b : Bool)
    (a : b=false → P m) (c : P (m+2)) :
    P (m+2*(if b then 1 else 0)) := by
  cases b
  · exact a rfl
  exact c

theorem one (f : Raw) (h : Three f) :
    Sharp.feasible f (Sharp.budget f + 2*(if lost f then 1 else 0)) :=
  choose_budget (Sharp.feasible f) (Sharp.budget f) (lost f)
    (fun q => (Sharp.yes_iff f h).mpr (lost_false.mp q)) (Sharp.upper f)

theorem solves : Ring.Solves B.group (fun i => lost (B.forms i)) :=
  fun i => one (B.forms i) (B.three i)

theorem stops : Ring.Stops B.group (fun i => lost (B.forms i)) :=
  fun i h p => (lost_true.mp h) ((Sharp.yes_iff (B.forms i) (B.three i)).mp p)

theorem backs : Ring.Solves B.group (fun _ => true) :=
  fun i => Sharp.upper (B.forms i)

theorem result : Result B.group (fun i => lost (B.forms i)) B.board (4*(k*B.step)) :=
  @MDStair.combined k (fun i => lost (B.forms i)) B.size B.step B.pos B.pos_size B.far
    B.group B.legal B.solves B.stops B.backs

#print axioms result

end Batch
end MDFlow.Input

