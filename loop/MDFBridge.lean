-- SPDX-License-Identifier: MIT
-- 从原始布尔输入到任意合法细分网的可行性及显式保底字。
import MDFCount
namespace MDFlow.Input
open DirectedTRVB MDScene
variable {cs : Raw} {X : Type} (s : Split (net cs).wire X)

def wideTrace := widen s (modes cs) (trace cs)

theorem wide_equivalent (h : Three cs) :
    WidePossible s (net cs).guard false ↔ Sat cs :=
  (subdivision (net cs) s false).symm.trans (equivalent h)

theorem wide_backup :
    WideValid s (modes cs) (wideTrace s) ∧ modes cs (net cs).guard=true :=
  ⟨(backup cs).1.widen s,(backup cs).2⟩

theorem trace_size (cs : Raw) : (trace cs).length+1=width cs := by
  rw [valid_length (backup cs).1]
  rfl

theorem wide_trace_size (e : Enum X) :
    (wideTrace s).length+1=width cs+2*e.seq.length := by
  rw [wide_length (N:=net cs) (wide_backup s).1 e]
  unfold width taps clocks
  omega

theorem compile (h : Three cs) (e : Enum X) :
    (WidePossible s (net cs).guard false ↔ Sat cs) ∧
    WideValid s (modes cs) (wideTrace s) ∧ modes cs (net cs).guard=true ∧
    (wideTrace s).length+1=width cs+2*e.seq.length ∧
    width cs≤74*cs.length+34 :=
  ⟨wide_equivalent s h,(wide_backup s).1,(wide_backup s).2,
   wide_trace_size s e,(linear h).2.2⟩

#print axioms wide_equivalent
#print axioms wide_backup
#print axioms wide_trace_size
#print axioms compile
end MDFlow.Input
