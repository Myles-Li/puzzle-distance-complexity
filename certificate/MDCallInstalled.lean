-- SPDX-License-Identifier: MIT
-- 从实际门网直接给出逐牌表。此处不再假定几何图、装配或额外有限编号。
import MDFrame
import MDCallGrid
import MDLayout
import MDFCount
namespace MDCalls
open MDScene MDFlow MDVisit MDJoin MDGrid
variable {T C : Type} [DecidableEq T] [DecidableEq C] (N : MDFlow.Net T C)

theorem installed : Installed (layout N) N.guard (fixtures N) :=
  plugged N _ (fun _ => rfl) (fun _ => rfl) rfl

theorem installed_root : Root (layout N) := ⟨rfl,rfl,rfl⟩

def units : DirectedTRVB.Enum (Units T C (Crossing N)) :=
  union (union N.taps (union N.clocks (crossings N)))
    (optional (union (portEnum N.taps N.clocks) (double (crossings N))))

theorem units_size : (units N).seq.length =
    4*N.taps.seq.length + 3*N.clocks.seq.length + 3*(crossings N).seq.length + 1 := by
  unfold units
  simp only [union_size,optional_size,port_size,double_size]
  omega

def printing : Stock := shell (figure (units N) (ready N) (installed N)).base

theorem printed : BoardOK (layout N).n (printing N) :=
  figure_board _ _ _ (installed_root N)

theorem printed_short (x a : Cell) (m : (x,a)∈printing N) : md x a≤2 :=
  figure_short _ _ _ _ _ m

#print axioms installed
#print axioms installed_root
#print axioms units_size
#print axioms printing
#print axioms printed
#print axioms printed_short
end MDCalls
