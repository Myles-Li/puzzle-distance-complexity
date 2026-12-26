-- SPDX-License-Identifier: MIT
-- 小方块边界的格口。相邻两块在不同格结束和开始，两格距离恰为一。
import MDRails
namespace MDGrid
open MDScene
variable {T C : Type} [DecidableEq T] [DecidableEq C] (N : MDFlow.Net T C)

def vEdge (x y : Nat) (bottom : Bool) : Spot :=
  (17*(x:Int),40+17*(y:Int)+(if bottom then 8 else -8))
def hEdge (x y : Nat) (right : Bool) : Spot :=
  (17*(x:Int)+(if right then 8 else -8),40+17*(y:Int))

namespace Rail
def entry : Rail T C → Spot
  | .v e b k =>
    if b=false ∧ k=row N e then hEdge (col N e b) k (west N e)
    else vEdge (col N e b) k (!b)
  | .h e k => hEdge k (row N e) (west N e)

def exit : Rail T C → Spot
  | .v e b k =>
    if b=true ∧ k=row N e then hEdge (col N e b) k (!(west N e))
    else vEdge (col N e b) k b
  | .h e k => hEdge k (row N e) (!(west N e))

theorem plain_ends (a : Rail T C) :
    (install (fixing N a) (plain N a)).start=entry N a ∧
    (install (fixing N a) (plain N a)).stop=exit N a := by
  cases a with
  | v e b k =>
    cases b <;> by_cases eq : k=row N e <;> cases f : west N e <;>
      simp [plain,fixing,install,Patch.simple,Patch.vert,Patch.turnIn,Patch.turnOut,
        MDVisit.Mount.atCell,entry,exit,vEdge,hEdge,center,f,eq] <;> omega
  | h e k =>
    cases f : west N e <;>
      simp [plain,fixing,install,Patch.horiz,MDVisit.Mount.atCell,
        entry,exit,hEdge,center,f] <;> omega

theorem sew_ends (x : Crossing N) (b : Bool) :
    let a := seat N x b
    let r := splice (crossMount N x) x b
    r.start=entry N a ∧ r.stop=exit N a := by
  have ne := Nat.ne_of_lt x.property.1
  cases b <;> cases f : west N x.val.1 <;> cases d : x.val.2.2 <;>
    simp [seat,splice,install,Rope.start,Rope.stop,Patch.pre,Patch.post,
      Patch.left,Patch.right,Patch.above,Patch.under,crossMount,MDVisit.Mount.atCell,
      entry,exit,vEdge,hEdge,center,f,d,ne] <;> omega

theorem ends (a : Rail T C) :
    (lay N a).start=entry N a ∧ (lay N a).stop=exit N a := by
  unfold lay
  cases eq : MDGrid.lookup N (atBlock N a) with
  | none => exact plain_ends N a
  | some x =>
    have h := sew_ends N x a.vertical
    have k := named N ((lookup_yes N).mp eq)
    dsimp only at h
    rw [←k] at h
    exact h

end Rail
end MDGrid

