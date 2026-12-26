-- SPDX-License-Identifier: MIT
-- 每个原端口的入口前、出口后分别放置专属附加记录。
import MDFPriority
namespace MDFlow.Priority
open MDScene Port DirectedTRVB
variable {V C : Type} (S : Schema V C) (ρ : Gate V C → Bool)

def prior : Event V C → List (New V C)
  | .tap (.inr s) i => if S.neg s.1 then [mark s i false] else []
  | _ => []

def later : Event V C → List (New V C)
  | .tap (.inr s) i => if S.neg s.1 then [] else [mark s i true]
  | .back (.inr s) => [mark s false (S.neg s.1),mark s true (S.neg s.1)]
  | _ => []

def piece (i : Event V C) := prior S i ++ [lift i] ++ later S (out ρ i)
def trace (xs : List (Event V C)) := gather (piece S ρ) xs
def exit (p : Base (Gate V C) C) := (embed p).map (undo S)
variable [DecidableEq V] [DecidableEq C]

theorem exit_wire (p : Base (Gate V C) C) :
    wire S (exit S p)=(embed (S.net.wire p)).map (pre S) := by
  rw [wire,exit,(inv S _).2.1,extend_old]

theorem enter {p : Base (Gate V C) C} {i : Event V C} (h : S.net.wire p=some i) :
    Follows (wire S) ρ (exit S p) (prior S i ++ [lift i]) (some (lift (out ρ i))) := by
  have a := exit_wire S p
  rw [h] at a
  change wire S (exit S p)=some (pre S (lift i)) at a
  rw [←lift_out]
  cases i with
  | back _ => exact .step a .done
  | clock _ _ => exact .step a .done
  | tap t b =>
    cases t with
    | inl _ => exact .step a .done
    | inr s =>
      cases g : S.neg s.1 with
      | false =>
        simp only [prior,lift,pre,g,Bool.false_eq_true,if_false,List.nil_append] at a ⊢
        exact .step a .done
      | true =>
        simp only [prior,lift,pre,g,if_true,List.cons_append,List.nil_append] at a ⊢
        refine .step a (.step ?_ .done)
        simp [wire,out,post,extend,mark,pre,g]

theorem leave (u : Event V C) :
    Follows (wire S) ρ (some (lift u)) (later S u) (exit S (some u)) := by
  cases u with
  | clock _ _ => exact .done
  | tap t b =>
    cases t with
    | inl _ => exact .done
    | inr s =>
      cases h : S.neg s.1 <;> simp [later,exit,embed,lift,undo,h]
      · refine .step ?_ .done
        simp [wire,post,mark,pre,extend,h]
      · exact .done
  | back t =>
    cases t with
    | inl _ => exact .done
    | inr s =>
      simp only [later,exit,embed,Option.map,lift,undo]
      refine .step ?_ (.step ?_ .done)
      · cases h : S.neg s.1 <;> simp [wire,post,mark,pre,extend,h]
      · cases h : S.neg s.1 <;> simp [wire,out,post,mark,pre,extend,h]

theorem follow {p q : Base (Gate V C) C} {xs : List (Event V C)}
    (h : Follows S.net.wire ρ p xs q) :
    Follows (wire S) ρ (exit S p) (trace S ρ xs) (exit S q) := by
  induction h with
  | done => exact .done
  | step e _ ih => exact ((enter S ρ e).cat (leave S ρ _)).cat ih

def word := trace S ρ (S.word ρ)

theorem route : Route (net S).wire ρ (word S ρ) := by
  obtain ⟨q,h,e⟩ := S.route ρ
  refine ⟨exit S q,follow S ρ h,?_⟩
  change wire S (exit S q)=none
  rw [exit_wire,e]
  rfl

#print axioms route
end MDFlow.Priority
