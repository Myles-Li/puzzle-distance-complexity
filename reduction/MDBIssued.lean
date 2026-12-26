-- SPDX-License-Identifier: MIT
import MDBPriority
import MDBPrint
import MDFPriorityBudget
/-!
三槽表直接启动优先次序编译。无指定赋值时输出保底方向串，
满足赋值给定时输出对应严格解。运行时只传入有序记录。
-/
namespace MDBudget.PriorityBoard
open MDFlow.Bip.Source (n m satCount sat_card Satisfies)
open MDFlow.Parsimonious MDBudget.Match
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4000
variable {I J : Type} [DecidableEq I] [DecidableEq J] (F : MDFlow.Triple I J)

def Legal (f : FromTriple.Formula I J) (w : Priority.Witness I) :=
  ∃ (G : MDFlow.Triple I J) (x : Option (I → Bool)),
    f=FromTriple.encode G ∧ w=Priority.labels G x

theorem allowed (x : Option (I → Bool)) :
    Legal (FromTriple.encode F) (Priority.labels F x) := ⟨F,x,rfl,rfl⟩

theorem safe {f : FromTriple.Formula I J} {w : Priority.Witness I} (h : Legal f w) :
    Source.Safe (Priority.bundle f w).val.1 := by
  obtain ⟨G,x,rfl,rfl⟩ := h
  exact (Priority.compile G x).1.1.safe

def generate (f : FromTriple.Formula I J) (w : Priority.Witness I) (u : Legal f w) :=
  Switches.print (Priority.bundle f w) (safe u)

def cost (d r : Nat) := Priority.cap d r+Switches.extra (size d r)+1

theorem issued (x : Option (I → Bool))
    (v : MDFlow.Valid (box F) (Priority.assignment F x) (Priority.output F x)) :
    let y := generate (FromTriple.encode F) (Priority.labels F x) (allowed F x)
    y.val=Output.expected (box F) (Priority.assignment F x) (Priority.output F x) ∧
    y.time≤cost (n F) (m F) := by
  have u := Priority.compile F x
  have z := Switches.print_ok (box F) (ρ:=Priority.assignment F x)
      (b:=Priority.bundle (FromTriple.encode F) (Priority.labels F x)) u.1.1 u.1.2 v
  refine ⟨z.1,Nat.le_trans z.2 ?_⟩
  have eq : (MDGrid.layout (box F)).n=size (n F) (m F) := fit F
  rw [eq,cost]
  exact Nat.succ_le_succ (Nat.add_le_add_right u.2 _)

def result (ds : List MDJoin.Arrow.Dir) : Output.Result :=
  ⟨side (box F),Output.entries (side (box F)) (start (box F)),ds⟩

theorem reserved :
    let y := generate (FromTriple.encode F) none (allowed F none)
    y.val=result F (spare F) ∧ y.time≤cost (n F) (m F) :=
  issued F none (backup F).1

theorem assigned (x : I → Bool) (p : Satisfies F x) :
    let y := generate (FromTriple.encode F) (some (Priority.input F x)) (allowed F (some x))
    y.val=result F (emit F x) ∧ y.time≤cost (n F) (m F) :=
  issued F (some x) (MDFlow.Parsimonious.forward F p).1

#print axioms issued
#print axioms reserved
#print axioms assigned
end MDBudget.PriorityBoard
