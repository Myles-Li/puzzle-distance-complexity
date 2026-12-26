-- SPDX-License-Identifier: MIT
import MDBComplete
import MDBOther
/-!
交付盘面是按行数字数组，附方向串。算法只需明文的变量和门表。
两类输出均给出编译上界以及具体接受分支数。
-/
namespace MDBudget.PriorityBoard
open MDFlow.Boolean MDFlow.Bip MDJoin MDBudget.Match
set_option maxHeartbeats 2500000
set_option maxRecDepth 6600
set_option synthInstance.maxSize 5000

structure Puzzle where
  n : Nat
  cells : Array Nat
  steps : List Arrow.Dir

def render (x : Output.Result) : Bill Puzzle :=
  let u := Raster.load x.n x.sheet
  ⟨⟨x.n,u.val,x.steps⟩,u.time+1⟩

def gridCost (n : Nat) := 2*(n*n)+2

section General
variable {I J : Type} [DecidableEq I] [DecidableEq J] (F : MDFlow.Triple I J)

def cells := (Raster.load (side (box F)) (Output.entries (side (box F)) (start (box F)))).val
def puzzle (ds : List Arrow.Dir) : Puzzle := ⟨side (box F),cells F,ds⟩

theorem packed : Raster.Packed (side (box F)) (start (box F)) (cells F) :=
  (Raster.load_ok (solid (box F))).1

theorem render_ok (ds : List Arrow.Dir) :
    (render (result F ds)).val=puzzle F ds ∧
    (render (result F ds)).time≤gridCost (side (box F)) := by
  have h := (Raster.load_ok (solid (box F))).2
  have z : 0<side (box F) := by rw [fit,size];omega
  have t := Nat.mul_pos z z
  simp only [render,result,h,gridCost]
  exact ⟨rfl,by omega⟩

end General

variable {I : Type} [DecidableEq I] {q : Nat} (D : Circuit I q)

def present (b : Bool) (t : FromCircuit.Table I q) (ok : FromCircuit.Valid t) :=
  (actual b t ok).bind render

def scaleSide (b : Bool) (v q : Nat) :=
  if b then 136*(23*v+155*q+61)+123 else 136*(16*v+37*q+8)+123

def charge (b : Bool) (v q : Nat) := cap b v q+gridCost (scaleSide b v q)+1

theorem printed (b : Bool) :
    let z := present b (FromCircuit.encode D) (FromCircuit.valid D)
    z.val=(if b then puzzle (Extra.add D.triple) (known D.triple)
      else puzzle D.triple (spare D.triple)) ∧ z.time≤charge b D.inputs.seq.length q := by
  have k := assembled D b
  change ((issuedCircuit D b).bind render).val=_ ∧ ((issuedCircuit D b).bind render).time≤_
  dsimp only [Bill.bind]
  rw [k.1]
  unfold charge
  cases b
  · have w := render_ok D.triple (spare D.triple)
    rw [(dimensions D).1] at w
    exact ⟨w.1,Nat.succ_le_succ (Nat.add_le_add k.2 w.2)⟩
  have w := render_ok (Extra.add D.triple) (known D.triple)
  rw [(dimensions D).2] at w
  exact ⟨w.1,Nat.succ_le_succ (Nat.add_le_add k.2 w.2)⟩

#print axioms printed
end MDBudget.PriorityBoard
