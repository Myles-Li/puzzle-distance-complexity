-- SPDX-License-Identifier: MIT
-- 位串、标记位置和接入树的双向标签。读数来自图的全部接入树，无需平行伙伴假设。
import TileIncidence
import SignalInput
import GridHamming
namespace TileNet
open DirectedTRVB Upper.Forge
variable {W : Type} [DecidableEq W] {e : Enum W} {d : Digraph W} {b : Bool}
  {a : Tiles.Map} {m : Nat}

structure Marking (e : Enum W) (m : Nat) where
  signal : Fin m → Edge W
  unique : Marked.Injective (tagPipe e signal)
  member : ∀ j, tagPipe e signal j ∈ rest e

namespace Marking

def by_sources (e : Enum W) (signal : Fin m → Edge W)
    (one : Marked.Injective (fun j => (signal j).1)) (remote : ∀ j, (signal j).1 ≠ none) :
    Marking e m :=
  ⟨signal,pipe_ids e one,fun j => (active_pin e signal j (remote j)).1⟩

def quiet (e : Enum W) : Marking e 0 :=
  ⟨fun i => Fin.elim0 i,fun {i _} => Fin.elim0 i,fun i => Fin.elim0 i⟩

def wires (x : Marking e m) : Grid.Wires m :=
  ⟨tagPipe e x.signal,fun j => tagged e x.signal (j,false),
    fun j => tagged e x.signal (j,true),fun _ _ h => x.unique h⟩

def params (x : Marking e m) (d : Digraph W) (b : Bool) (bias : Nat)
    (z : SwitchCost.Bits m) : Tiles.Map.Params :=
  ⟨m,bias,count e,P,Q,rest e,graph e d b,x.wires.tags z⟩

def kit (x : Marking e m) (d : Digraph W) (b : Bool) (bias : Nat) (z : SwitchCost.Bits m)
    (a : Tiles.Map) (bank : Nat → Grid.Parts) :=
  (x.params d b bias z).kit a bank

variable (x : Marking e m) {z y : SwitchCost.Bits m} {vs : List Nat} {i : Bool}
  {bias : Nat} {bank : Nat → Grid.Parts}

theorem selected_iff :
    Selected e x.signal y vs ↔ x.wires.Reads vs y := by
  constructor
  · intro h j
    exact ⟨(h j false).trans eq_comm,(h j true).trans eq_comm⟩
  intro h j s
  cases s
  · exact (h j).1.trans eq_comm
  exact (h j).2.trans eq_comm

theorem reads (tr : Junction.Tree (graph e d b) (remaining e i) vs) :
    x.wires.Reads vs (values e x.signal vs) :=
  x.selected_iff.mp (read_together tr x.signal)

theorem extremes (tr : Junction.Tree (graph e d b) (remaining e i) vs) (j : Fin m) :
    x.wires.left j ∈ vs ↔ x.wires.right j ∉ vs := by
  obtain ⟨left,right⟩ := x.reads tr j
  change _ ↔ ¬ x.wires.right j ∈ vs
  rw [left,right]
  cases values e x.signal vs j <;> decide

theorem readable (d : Digraph W) (b : Bool) (bias : Nat) (z : SwitchCost.Bits m)
    (a : Tiles.Map) (bank : Nat → Grid.Parts) :
    Readable (x.kit d b bias z a bank) (x.wires.tags z) := by
  intro j t hit i vs tr
  obtain ⟨k,rfl,rfl⟩ := (x.wires.tags_iff _ _ _).mp hit
  exact x.extremes (d:=d) (b:=b) (i:=i) tr k

theorem compatible (l : Layout e d b a) (low : bias≤1) (z : SwitchCost.Bits m) :
    (x.params d b bias z).Compatible a := by
  refine ⟨l.graph_ok,low,ids_clean e,ids_len e,?_⟩
  intro j t hit
  obtain ⟨h,rfl,rfl⟩ := (x.wires.tags_iff z j t).mp hit
  exact ⟨x.member h,l.endpoints x.signal h⟩

theorem named (l : Layout e d b a) (bias : Nat) (z : SwitchCost.Bits m)
    (bank : Nat → Grid.Parts) : Named (x.kit d b bias z a bank) := l.named

theorem hamming {r : Grid.Kit} {n : Nat}
    (slots : Grid.Marked r (x.wires.tags z)) (ready : r.Ready n)
    (sel : Selected e x.signal y vs) :
    r.plan.sw.distance vs r.plan.body = SwitchCost.distance z y :=
  slots.distance ready (x.selected_iff.mp sel)

theorem occupancy {r : Grid.Kit} {n : Nat}
    (slots : Grid.Marked r (x.wires.tags z)) (ready : r.Ready n) :
    TileCharge.flaggedCount r.plan.sw.active r.plan.body = m :=
  slots.active ready

#print axioms compatible
#print axioms readable
#print axioms hamming
end Marking
end TileNet

