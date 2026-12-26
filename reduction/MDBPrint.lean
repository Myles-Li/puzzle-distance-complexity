-- SPDX-License-Identifier: MIT
import MDBTurns
/-! 带模式实表的标准方盘与方向串输出。输入和运行时值均不携带原网络的求值函数。 -/
namespace MDBudget.Switches
open MDGrid (layout)
open MDGrid.Tables MDFlow MDCalls MDBudget.Output
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 3000
variable {T C : Type} [DecidableEq T] [DecidableEq C]
    (N : MDFlow.Net T C) (a : Bits T) {ρ : T → Bool} {xs : List (Port T C)}

def output (xs : List (Port T C)) : Bill Output.Result :=
  let g := MDGrid.Tables.build N
  let b := book N g.val
  let u := turns N a g.val xs
  ⟨⟨(layout N).n,b.val,u.val⟩,liftTime (Source.width N) g.time+b.time+u.time+1⟩

def extra (n : Nat) := 905*((n*n+1)*(n*n+1))

theorem output_ok (k : a=N.taps.seq.map (fun i => (i,ρ i))) (v : MDFlow.Valid N ρ xs) :
    (output N a xs).val=expected N ρ xs ∧
    (output N a xs).time≤extra (layout N).n := by
  have g := MDGrid.Tables.audited N
  have b := book_ok N
  have h := build_ok N v
  have u := turns_ok N a (ρ:=ρ) k v
  have z : size N≤(layout N).n*(layout N).n := by have b₁ := (Output.area N).1; omega
  have w := Nat.add_le_add_right z 1
  have r := Nat.mul_le_mul w w
  simp only [Output.build,g.1,overhead] at h
  simp only [output,g.1,b.1,u.1,extra]
  rw [b.1] at h
  exact ⟨rfl,by omega⟩

abbrev Packet (T C : Type) := Source.Data T C × Bits T
def print (b : Bill (Packet T C)) (z : Source.Safe b.val.1) : Bill Output.Result :=
  let r := output (Source.network b.val.1 z) b.val.2 b.val.1.trace
  ⟨r.val,b.time+r.time+1⟩

theorem print_ok {b : Bill (Packet T C)} (r : Source.Ready N xs b.val.1)
    (k : b.val.2=N.taps.seq.map (fun i => (i,ρ i))) (v : MDFlow.Valid N ρ xs) :
    (print b r.safe).val=expected N ρ xs ∧
    (print b r.safe).time≤b.time+extra (layout N).n+1 := by
  simp only [print,Source.network_eq r,r.s]
  have w := output_ok N b.val.2 (ρ:=ρ) k v
  exact ⟨w.1,Nat.succ_le_succ (Nat.add_le_add_left w.2 b.time)⟩

#print axioms output_ok
#print axioms print_ok
end MDBudget.Switches
