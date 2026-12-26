-- SPDX-License-Identifier: MIT
-- 优先级网络的具名实表编译。网络建表和已知轨迹费用均至多二次。
import MDFPriorityAssemble
import MDBPlain
namespace MDBudget.Priority
open MDFlow MDFlow.Bip.Source
variable {I J : Type} [DecidableEq I] [DecidableEq J]
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1600000

def bundle (a : FromTriple.Formula I J) (x : Witness I) : Bill (Result I J) :=
  (Plain.build a).bind (fun d => assemble d x)

def cap (d r : Nat) :=
  let t := 6*d+2*r+1
  let c := r+2*d
  Plain.cap d r+assembleCost d t c (3*t+2*c+1) (3*t+2*(5*c)+1)+1

theorem compile (F : MDFlow.Triple I J) (x : Option (I → Bool)) :
    Ok F x (bundle (FromTriple.encode F) (labels F x)).val ∧
    (bundle (FromTriple.encode F) (labels F x)).time≤cap (n F) (m F) := by
  obtain ⟨a,b⟩ := Plain.built F
  obtain ⟨u,y⟩ := assembled F x a
  have t : F.net.taps.seq.length=6*n F+2*m F+1 := (Plain.counts F).2.2
  have c : F.net.clocks.seq.length=m F+2*n F := (Plain.counts F).2.1
  have l : (network F).taps.seq.length=F.net.taps.seq.length := rfl
  have k : (network F).clocks.seq.length=5*F.net.clocks.seq.length :=
    (MDFlow.Priority.sizes F.schema).2
  unfold Source.width at y
  rw [l,k,t,c] at y
  exact ⟨u,Nat.succ_le_succ (Nat.add_le_add b y)⟩

def input (F : MDFlow.Triple I J) (x : I → Bool) := F.atoms.seq.map (fun i => (i,x i))

theorem certified (F : MDFlow.Triple I J) (x : I → Bool) :
    let b := bundle (FromTriple.encode F) (some (input F x))
    Source.Ready (MDFlow.Priority.net F.schema) (Parsimonious.play F x) b.val.1 ∧
    b.val.2=(MDFlow.Priority.net F.schema).taps.seq.map (fun t => (t,Parsimonious.encode F x t)) ∧
    b.time≤cap (n F) (m F) := by
  obtain ⟨⟨p,q⟩,a⟩ := compile F (some x)
  exact ⟨p,q,a⟩

theorem taken (F : MDFlow.Triple I J) :
    let b := bundle (FromTriple.encode F) none
    Source.Ready (MDFlow.Priority.net F.schema) (Parsimonious.rescue F) b.val.1 ∧
    b.val.2=(MDFlow.Priority.net F.schema).taps.seq.map (fun t => (t,Parsimonious.safety F t)) ∧
    b.time≤cap (n F) (m F) := by
  obtain ⟨⟨p,q⟩,a⟩ := compile F none
  exact ⟨p,q,a⟩

def build (a : FromTriple.Formula I J) (x : Witness I) :=
  let b := bundle a x
  Bill.mk b.val.1 b.time

theorem built (F : MDFlow.Triple I J) (x : I → Bool) :
    let b := build (FromTriple.encode F) (some (input F x))
    Source.Ready (MDFlow.Priority.net F.schema) (Parsimonious.play F x) b.val ∧
    b.time≤cap (n F) (m F) :=
  ⟨(certified F x).1,(certified F x).2.2⟩

theorem rescued (F : MDFlow.Triple I J) :
    let b := build (FromTriple.encode F) none
    Source.Ready (MDFlow.Priority.net F.schema) (Parsimonious.rescue F) b.val ∧
    b.time≤cap (n F) (m F) :=
  ⟨(taken F).1,(taken F).2.2⟩

#print axioms certified
#print axioms taken
end MDBudget.Priority
