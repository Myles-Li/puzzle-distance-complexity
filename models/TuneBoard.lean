-- SPDX-License-Identifier: MIT
-- 一列输入中的每块盘可以是公式盘或调节矩形。只有公式盘需要附带解多出的两步。
import TuneRect
namespace MDFlow.Input.Tune
open ClearRows Parking OptimalSearch Belt.Reversed MDPad MDStair
open OptimalSearch.Sliding.Hard (Filled)
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

inductive Item
  | raw (f : Raw) (h : Three f)
  | strip (u : Nat)

namespace Item
def size : Item → Nat
  | .raw f _ => Sharp.side f
  | .strip u => u+2
def board : (i : Item) → Normal i.size
  | .raw f _ => Sharp.start f
  | .strip u => Strip.board u
def word : Item → List Pos
  | .raw f _ => steps (Sharp.side f) (Sharp.supplied f)
  | .strip u => Strip.word u
def pays : Item → Bool
  | .raw _ _ => true
  | .strip _ => false
noncomputable def bad : Item → Bool
  | .raw f _ => lost f
  | .strip _ => false

variable (i : Item)
theorem pos : 0<i.size := by
  cases i with
  | raw f _ => exact (Sharp.real f).pos
  | strip u => exact Nat.succ_pos _
theorem full : Filled i.size i.board := by
  cases i with
  | raw f _ => exact Sharp.filled f
  | strip u => exact (Strip.ring u).bare.full
theorem blank : i.board.2=corner i.size := by
  cases i with
  | raw f _ => exact Sharp.corner_blank f
  | strip u => rfl
theorem short : ∀ j, Geo.weight (rowGoal i.size) i.board j≤2 := by
  cases i with
  | raw f _ => exact Sharp.short f
  | strip u => exact (Strip.ring u).bare.short
theorem supplied : Track i.board i.word (rowGoal i.size) := by
  cases i with
  | raw f _ =>
    exact @track_steps (Sharp.side f) (Sharp.start f) (rowGoal (Sharp.side f))
      (Sharp.supplied f) (Sharp.supplied_ok f).1
  | strip u => exact Strip.supplied u
theorem length : i.word.length=Geo.score i.size i.board+2*(if i.pays then 1 else 0) := by
  cases i with
  | raw f _ =>
    change (steps (Sharp.side f) (Sharp.supplied f)).length=Sharp.budget f+2
    rw [steps,List.length_map,(Sharp.supplied_ok f).2]
  | strip u => exact Strip.exact_size u
theorem solve : Walk (RealEdge i.size) i.board
    (Geo.score i.size i.board+2*(if i.bad then 1 else 0)) (rowGoal i.size) := by
  cases i with
  | raw f h => exact Batch.one f h
  | strip u =>
    have a := (Strip.supplied u).walk
    rw [Strip.exact_size] at a
    exact a
theorem stop : i.bad=true →
    ¬Walk (RealEdge i.size) i.board (Geo.score i.size i.board) (rowGoal i.size) := by
  cases i with
  | raw f h => exact fun a p => (lost_true.mp a) ((Sharp.yes_iff f h).mp p)
  | strip => intro h; contradiction
end Item

structure Line (k : Nat) where
  atI : Fin k → Item
  D : Nat
  pos : 1≤k
  far : ∀ i, (atI i).size+4*k+8≤D

namespace Line
variable {k : Nat} (L : Line k)
def size (i : Fin k) := (L.atI i).size
def side := span k L.D
def group : Puzzles L.size := fun i => (L.atI i).board
def R := MDStair.make L.size L.D L.pos (fun i => (L.atI i).pos) L.far
def board := L.R.board L.group
def word := L.R.emit (fun i => (L.atI i).word) (Belt.indices k)
def M := Geo.score L.side L.board
noncomputable def errors := cost (fun i => (L.atI i).bad)
def extra := cost (fun i => (L.atI i).pays)

theorem legal : Legal L.group := ⟨fun i => (L.atI i).full,
  fun i => (L.atI i).blank,fun i => (L.atI i).short⟩
theorem stops : Ring.Stops L.group (fun i => (L.atI i).bad) := fun i => (L.atI i).stop
theorem solves : Ring.Solves L.group (fun i => (L.atI i).bad) := fun i => (L.atI i).solve
theorem facts : Filled L.side L.board ∧ L.board.2=corner L.side ∧
    (∀ i, Geo.weight (rowGoal L.side) L.board i≤2) ∧ L.M=4*(k*L.D)+mass L.group := by
  obtain ⟨a,b⟩ := Ring.printed L.R.bare L.legal (Belt.index_fresh _)
  refine ⟨a.full,a.blank,a.short,?_⟩
  rw [←make_length L.size L.D L.pos (fun i => (L.atI i).pos) L.far]
  exact b

theorem supplied : Track L.board L.word (rowGoal L.side) ∧ L.word.length=L.M+2*L.extra := by
  have q := @Ring.emit_ok k _ k L.size L.group _ L.R
    (fun i => (L.atI i).word) (fun i => (L.atI i).pays) L.legal (Belt.index_fresh _)
    (fun i => (L.atI i).supplied) (fun i => (L.atI i).length)
  exact ⟨q.1,q.2.1⟩

theorem space : 4*k+8≤L.side := by
  unfold side span
  have s := L.far ⟨0,L.pos⟩
  have v : 1*L.D≤(k+1)*L.D := Nat.mul_le_mul_right L.D (Nat.succ_pos k)
  rw [Nat.one_mul] at v
  omega

#print axioms facts
#print axioms supplied
end Line
end MDFlow.Input.Tune
