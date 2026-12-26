-- SPDX-License-Identifier: MIT
-- 纯端口的访问表与各门物理词表的接口。约定 none 只表示根端口。
import MDFChrono
import MDWords

namespace MDCalls
open MDFlow MDScene MDVisit
abbrev Node (T C X : Type) := Sum T (Sum C X)
abbrev Call (T C X : Type) := Mark T C X × Mark T C X
abbrev Calls (T C X : Type) := List (Call T C X)

variable {T C X : Type} {w : Wire T C} {s : Split w X}

def node : Mark T C X → Node T C X
  | .inl (.tap t _) => .inl t
  | .inl (.back t) => .inl t
  | .inl (.clock c _) => .inr (.inl c)
  | .inr (x,_) => .inr (.inr x)

theorem owner_some (i : Mark T C X) : owner (some i)=some (node i) := by
  rcases i with (⟨_|_|_⟩|⟨x,b⟩) <;> rfl

inductive Run (next : Wide T C X → Wide T C X) : Wide T C X → Calls T C X → Prop
  | stop {p} (finish : next p=none) : Run next p []
  | step {p i o cs} (entry : next p=some i)
      (tail : Run next (some o) cs) : Run next p ((i,o)::cs)

def Matched (cs : Calls T C X) := ∀ c ∈ cs, node c.1=node c.2

def pair (ρ : T → Bool) (i : Mark T C X) : Call T C X := (i,wideOut ρ i)
def build (ρ : T → Bool) (xs : List (Mark T C X)) := xs.map (pair ρ)
def actual (L : Layout s) (cs : Calls T C X) : Word :=
  cs.map (fun c => (L.inp (some c.1),L.outp (some c.2)))

variable [DecidableEq T]

def piece (guard : T) : Node T C X → Piece
  | .inl t => if t=guard then backup else MDVisit.tap
  | .inr (.inl _) => MDVisit.clock
  | .inr (.inr _) => MDVisit.cross

def inPos (guard : T) : Mark T C X → Cell
  | .inl (.tap t b) => tapIn (decide (t=guard)) b
  | .inl (.back _) => returnIn
  | .inl (.clock _ b) => clockIn b
  | .inr (_,b) => crossIn b

def outPos (guard : T) : Mark T C X → Cell
  | .inl (.tap t b) => tapOut (decide (t=guard)) b
  | .inl (.back _) => callOut
  | .inl (.clock _ b) => clockOut b
  | .inr (_,b) => crossOut b

def mounted (guard : T) (mounts : Node T C X → Mount) (g : Node T C X) :=
  (mounts g).install (piece guard g)

structure Installed (L : Layout s) (guard : T) (mounts : Node T C X → Mount) : Prop where
  input : ∀ i, L.inp (some i)=(mounts (node i)).atCell (inPos guard i)
  output : ∀ i, L.outp (some i)=(mounts (node i)).atCell (outPos guard i)
  core : ∀ g, L.core (some g)=(mounted guard mounts g).core

variable [DecidableEq C] [DecidableEq X]

def project (g : Node T C X) (cs : Calls T C X) : Calls T C X :=
  cs.filter (fun c => decide (node c.1=g))

def localWord (L : Layout s) (g : Node T C X) (cs : Calls T C X) :=
  actual L (project g cs)

def rawWord (guard : T) (g : Node T C X) (cs : Calls T C X) : Word :=
  (project g cs).map (fun c => (inPos guard c.1,outPos guard c.2))

def Works (L : Layout s) (guard : T) (mounts : Node T C X → Mount)
    (paid : Bool) (cs : Calls T C X) (g : Node T C X) :=
  if paid && decide (g=Sum.inl guard) then
    Extra (mounted guard mounts g) (localWord L g cs)
  else Legal (mounted guard mounts g) (localWord L g cs)

#print axioms node
#print axioms Installed
#print axioms Run
#print axioms project
#print axioms Works
end MDCalls
