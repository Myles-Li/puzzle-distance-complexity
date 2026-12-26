-- SPDX-License-Identifier: MIT
-- 对一个电路输入赋值，电路每个门的值都唯一，故赋值数不变。
import MDFBooleanClauses
namespace MDFlow.Boolean.Circuit
open MDFlow.Bip MDFlow.Bip.Source
variable {I : Type} {q : Nat} (C : Circuit I q)

theorem forward (h : C.Ordered) (x : I → Bool) (u : C.accepts x=true) :
    Satisfies C.triple (C.eval x) ∧ read (C.eval x)=x :=
  ⟨(C.clauses _).mpr ⟨C.sound h x,u⟩,C.read_eval x⟩

theorem backward (h : C.Ordered) (w : Signal I q → Bool) (a : Satisfies C.triple w) :
    C.accepts (read w)=true ∧ C.eval (read w)=w := by
  obtain ⟨s,t⟩ := (C.clauses w).mp a
  have k := C.inverse h s
  exact ⟨by rw [accepts,k,t],k⟩

variable [DecidableEq I]

def number := ((allBits C.inputs).seq.filter C.accepts).length

theorem card : Card (fun x => C.accepts x=true) C.number := by
  refine ⟨_,apart_keep (allBits C.inputs).clean C.accepts,?_,rfl⟩
  intro x
  simp [List.mem_filter,(allBits C.inputs).every]

theorem parsimonious (h : C.Ordered) : C.number=satCount C.triple :=
  (transfer C.card C.eval read (C.forward h) (C.backward h)).unique (sat_card C.triple)

#print axioms card
#print axioms parsimonious
end MDFlow.Boolean.Circuit
