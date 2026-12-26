-- SPDX-License-Identifier: MIT
-- 原线从输出列向下，在该列编号对应的高度横行，再沿输入列上行。
import MDSegments
import MDVPiece
namespace MDGrid
open MDScene
variable {T C : Type} [DecidableEq T] [DecidableEq C] (N : MDFlow.Net T C)

def col (e : Pin T C) (b : Bool) :=
  if b then column N e true else column N (N.wire e) false

def row (e : Pin T C) := col N e true

def between (l x r : Nat) := l < x ∧ x < r ∨ r < x ∧ x < l

instance (l x r : Nat) : Decidable (between l x r) := by unfold between; infer_instance

-- 一次相交记录水平原线、垂直原线及垂直原线的半边。
abbrev Key (T C : Type) := Pin T C × Pin T C × Bool

def hits (k : Key T C) :=
  row N k.1 < row N k.2.1 ∧ between (col N k.1 true) (col N k.2.1 k.2.2) (col N k.1 false)

instance (k : Key T C) : Decidable (hits N k) := by unfold hits; infer_instance

abbrev Crossing := {k : Key T C // hits N k}

def center (x y : Nat) : Spot := (17*(x:Int),40+17*(y:Int))

def west (e : Pin T C) := decide (col N e false < col N e true)

def crossMount (x : Crossing N) : MDVisit.Mount :=
  ⟨center (col N x.val.2.1 x.val.2.2) (row N x.val.1),west N x.val.1,!x.val.2.2⟩

def crossPos (vertical outgoing : Bool) : Spot :=
  if outgoing then (if vertical then (2,1) else (2,0))
  else (if vertical then (-1,0) else (-1,1))

def xport (z : Crossing N × Bool) (b : Bool) : Spot :=
  (crossMount N z.1).atCell (crossPos z.2 b)

def xcore (x : Crossing N) : List Spot :=
  ((crossMount N x).install MDVisit.cross).core

def source (z : Crossing N × Bool) : Pin T C :=
  if z.2 then z.1.val.2.1 else z.1.val.1

def plug (gate : Pin T C → Bool → Spot) : Wide T C (Crossing N) → Bool → Spot
  | none => gate none
  | some (.inl i) => gate (some i)
  | some (.inr z) => xport N z

def core (basic : Option (Sum T C) → List Spot) :
    UnitId T C (Crossing N) → List Spot
  | none => basic none
  | some (.inl t) => basic (some (.inl t))
  | some (.inr (.inl c)) => basic (some (.inr c))
  | some (.inr (.inr x)) => xcore N x

end MDGrid

