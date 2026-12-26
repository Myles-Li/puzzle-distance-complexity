-- SPDX-License-Identifier: MIT
-- 在实际布线图上读取门的平移、两轴反射及所有进出口。每条等式都对照直线段端点计算。
import MDCallPins
import MDHeads
import MDCross
namespace MDCalls
open MDScene MDFlow MDVisit MDGrid
variable {T C : Type} [DecidableEq T] [DecidableEq C] (N : MDFlow.Net T C)

def fixtures : Node T C (Crossing N) → Mount
  | .inl t => mount N (some (.inl t))
  | .inr (.inl c) => mount N (some (.inr c))
  | .inr (.inr x) => crossMount N x

theorem plug_input (i : Mark T C (Crossing N)) :
    plug N (nose N) (some i) false=(fixtures N (node i)).atCell (inPos N.guard i) := by
  rcases i with ((⟨t,b⟩|t|⟨c,b⟩)|⟨x,b⟩)
  all_goals try cases b
  all_goals try rfl
  all_goals by_cases eq : t=N.guard <;>
    simp [plug,nose,MDGrid.owner,localPort,node,fixtures,inPos,tapIn,eq]

theorem plug_output (i : Mark T C (Crossing N)) :
    plug N (nose N) (some i) true=(fixtures N (node i)).atCell (outPos N.guard i) := by
  rcases i with ((⟨t,b⟩|t|⟨c,b⟩)|⟨x,b⟩)
  all_goals try cases b
  all_goals try rfl
  all_goals by_cases eq : t=N.guard <;>
    simp [plug,nose,MDGrid.owner,localPort,node,fixtures,outPos,tapOut,eq]

theorem plugged {s : Split N.wire (Crossing N)} (L : Layout s)
    (inp : ∀ i, L.inp i = plug N (nose N) i false)
    (outp : ∀ i, L.outp i = plug N (nose N) i true)
    (cc : L.core = MDGrid.core N (centerCells N)) :
    Installed L N.guard (fixtures N) := by
  refine ⟨fun i => (inp _).trans (plug_input N i),fun i => (outp _).trans (plug_output N i),?_⟩
  intro g
  rw [cc]
  rcases g with (t|c|x) <;> rfl

#print axioms plug_input
#print axioms plug_output
#print axioms plugged
end MDCalls
