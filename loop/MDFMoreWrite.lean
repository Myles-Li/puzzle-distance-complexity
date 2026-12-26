-- SPDX-License-Identifier: MIT
-- 从三槽表和按序赋值记录写出真实解。同一个程序也能写指定版本中的其余解。
import MDFMoreValues
namespace MDBudget.Forward
open MDFlow.Bip.Source (n m Satisfies)
open PriorityBoard
set_option maxHeartbeats 650000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 5300
variable {I J : Type} [DecidableEq I] [DecidableEq J]

def Ready (a : FromTriple.Formula I J) (xs : List (I × Bool)) :=
  ∃ (F : MDFlow.Triple I J) (x : I → Bool),
    a=FromTriple.encode F ∧ xs=Priority.input F x

variable (F : MDFlow.Triple I J) (x : I → Bool)
theorem ready : Ready (FromTriple.encode F) (Priority.input F x) := ⟨F,x,rfl,rfl⟩

variable {a : FromTriple.Formula I J} {xs : List (I × Bool)}
theorem before (h : Ready a xs) : Legal a (some xs) := by
  obtain ⟨D,w,rfl,rfl⟩ := h
  exact allowed D (some w)

theorem afterward (h : Ready a xs) :
    Legal (Extra.build a).val.1 (some (Extra.extend a xs).val) := by
  obtain ⟨D,w,rfl,rfl⟩ := h
  rw [(Extra.built D).1,(Extra.extend_ok D w).1]
  exact allowed (Extra.add D) (some (Extra.encode D (some w)))

@[nospecialize,noinline] def make (t : FromTriple.Formula I J) (labels : List (I × Bool))
    (h : Legal t (some labels)) := generate t (some labels) h

def submit (b : Bool) (t : FromTriple.Formula I J) (labels : List (I × Bool))
    (h : Ready t labels) : Bill Output.Result :=
  if b then
    let u := Extra.build t
    let w := Extra.extend t labels
    let q := make u.val.1 w.val (afterward h)
    ⟨q.val,u.time+w.time+q.time+1⟩
  else make t labels (before h)

def cap (b : Bool) (v r : Nat) :=
  if b then Extra.cap v r+Extra.extendCost v r+cost (v+r+1) (v+4*r)+1
  else cost v r

theorem generated (b : Bool) (p : Satisfies F x) :
    let z := submit b (FromTriple.encode F) (Priority.input F x) (ready F x)
    z.val=(if b then result (Extra.add F) (more F x) else result F (emit F x)) ∧
    z.time≤cap b (n F) (m F) := by
  cases b
  · exact assigned F x p
  have r := Extra.built F
  have s := Extra.extend_ok F x
  have h := Extra.forward F (some x) p
  have t := assigned (Extra.add F) (Extra.encode F (some x)) h.1
  have e := interchange (afterward (ready F x))
    (allowed (Extra.add F) (some (Extra.encode F (some x))))
    (congrArg Prod.fst r.1) (congrArg some s.1)
  dsimp only [submit,cap,if_true,make]
  rw [e]
  refine ⟨t.1,Nat.succ_le_succ (Nat.add_le_add (Nat.add_le_add r.2 s.2) ?_)⟩
  rw [←(Extra.sizes F).1,←(Extra.sizes F).2]
  exact t.2

#print axioms generated
end MDBudget.Forward
