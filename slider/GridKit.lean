-- SPDX-License-Identifier: MIT
import GridRaw
import GridClean

/-!
每条管独立给出素材表。自动生成 body 和 owner，
忽略为构造路径而添加的单格。后续证明不依赖单格的选择。
-/
namespace Grid
open TileCharge Physical Coarse

abbrev Parts := List Upper.Unit

def boxes : Parts → List Mark
  | [] => []
  | Upper.Unit.box m::s => m::boxes s
  | Upper.Unit.dot _::s => boxes s

def collectMarks (bank : Nat → Parts) : List Nat → List Mark
  | [] => []
  | j::js => boxes (bank j) ++ collectMarks bank js

def bases (s : Parts) := (boxes s).map Mark.lo

def ownerAt (bank : Nat → Parts) (m : Mark) : List Nat → Nat
  | [] => 0
  | j::js => if m.lo ∈ bases (bank j) then j else ownerAt bank m js

def without (special : List Cell) : List Mark → List Mark
  | [] => []
  | m::ms => if m.lo ∈ special then without special ms else m :: without special ms

structure Kit where
  M : Nat
  bias : Nat
  t : Nat
  P : Nat
  Q : Bool → Nat
  rest : Junction.Tubes
  g : Junction.Net
  drawing : Drawing
  size : Scale
  bank : Nat → Parts
  post : Nat → Option Post

namespace Kit

def ids (k : Kit) := k.P :: k.Q false :: k.Q true :: k.rest
def tip (k : Kit) (i : Bool) := 1900*(k.M+1) + if i then k.bias else 0
def heads (k : Kit) (i : Bool) := Upper.Corner.head (k.tip i) i
def special (k : Kit) := [(k.heads false).U,(k.heads false).N,(k.heads true).U,(k.heads true).N]
def all (k : Kit) := collectMarks k.bank k.ids
def raw (k : Kit) : Raw :=
  ⟨k.M,k.bias,k.t,k.P,k.Q,k.rest,k.g,k.drawing,k.size,
    without (k.special.map Mark.lo) k.all,fun m => ownerAt k.bank m k.ids,k.post⟩
abbrev plan (k : Kit) := k.raw.plan

structure Ready (k : Kit) (n : Nat) : Prop where
  frame : Frame k.drawing k.plan k.size
  total : k.ids.length = 3*k.t+2
  packed : ∀ j, j ∈ k.ids → Upper.Units.Packed (k.bank j)
  inhabited : ∀ j, j ∈ k.ids → ∃ m, Upper.Unit.box m ∈ k.bank j
  fit : ∀ j, j ∈ k.ids → ∀ m, Upper.Unit.box m ∈ k.bank j →
    ∀ x, x ∈ m.labels → Upper.On n x
  stamped : ∀ j, j ∈ k.ids → ∀ m, Upper.Unit.box m ∈ k.bank j →
    ∀ x, x ∈ m.labels → k.raw.Stamped j x
  heads : ∀ i, Upper.Unit.box (k.heads i).U ∈ k.bank (k.Q i) ∧
    Upper.Unit.box (k.heads i).N ∈ k.bank (k.Q i)
  leaves : ∀ i m, m ∈ Upper.Corner.leaves (k.tip i) i → Upper.Unit.box m ∈ k.bank (k.Q i)
  post : ∀ j u, k.post j = some u → j ∈ k.rest ∧ Divides k.drawing j u.cut ∧
    u.Internal k.size ∧ Upper.Unit.box (u.bridge k.size) ∈ k.bank j

#print axioms raw
#print axioms Ready

end Kit
end Grid
