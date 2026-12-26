-- SPDX-License-Identifier: MIT
-- 一条抽象接线分为若干直达段，交叉口的两路均保留原接线方向。
import MDFRoute
namespace MDScene
open MDFlow
abbrev Spot := Int × Int
abbrev Base (T C : Type) := Option (Port T C)
abbrev Wide (T C X : Type) := Option (Sum (Port T C) (X × Bool))
abbrev UnitId (T C X : Type) := Option (Sum T (Sum C X))
variable {T C X : Type}

def low (i : Base T C) : Wide T C X := i.map Sum.inl
def cross (x : X × Bool) : Wide T C X := some (.inr x)

def owner : Wide T C X → UnitId T C X
  | none => none
  | some (.inl (.tap t _)) => some (.inl t)
  | some (.inl (.back t)) => some (.inl t)
  | some (.inl (.clock c _)) => some (.inr (.inl c))
  | some (.inr (x,_)) => some (.inr (.inr x))

def adj (a b : Spot) :=
  (a.1=b.1 ∧ (a.2+1=b.2 ∨ b.2+1=a.2)) ∨
  (a.2=b.2 ∧ (a.1+1=b.1 ∨ b.1+1=a.1))

def inside (n : Nat) (a : Spot) :=
  0≤a.1 ∧ a.1<n ∧ 0≤a.2 ∧ a.2<n

def Fresh {A : Type} : List A → Prop
  | [] => True
  | x::xs => x∉xs ∧ Fresh xs

def Permutes {A : Type} (f : A → A) :=
  (∀ a b, f a=f b → a=b) ∧ ∀ b, ∃ a, f a=b

-- 中间点表不含端点。
def chain {A : Type} (R : A → A → Prop) (a : A) (mid : List A) (b : A) : Prop :=
  match mid with
  | [] => R a b
  | x::xs => R a x ∧ chain R x xs b

structure Split (w : Wire T C) (X : Type) where
  next : Wide T C X → Wide T C X
  via : Base T C → List (X × Bool)
  bij : Permutes next
  line : ∀ i, chain (fun a b => next a=b) (low i) ((via i).map cross) (low (w i))
  fresh : ∀ i, Fresh (via i)
  cover : ∀ z, ∃ i, z∈via i
  unique : ∀ i j z, z∈via i → z∈via j → i=j

variable {w : Wire T C}

structure Layout (s : Split w X) where
  n : Nat
  inp : Wide T C X → Spot
  outp : Wide T C X → Spot
  core : UnitId T C X → List Spot
  mid : Wide T C X → List Spot

def Layout.track {s : Split w X} (L : Layout s) (i : Wide T C X) :=
  L.outp i :: (L.mid i ++ [L.inp (s.next i)])

structure Ready {s : Split w X} (L : Layout s) : Prop where
  link : ∀ i, chain adj (L.outp i) (L.mid i) (L.inp (s.next i))
  single : ∀ i, Fresh (L.track i)
  fit : ∀ i c, c∈L.track i → inside L.n c
  only : ∀ i j c, c∈L.track i → c∈L.track j → i=j
  clear : ∀ i g c, c∈L.track i → c∈L.core g → False
  localFit : ∀ g c, c∈L.core g → inside L.n c
  separate : ∀ g h c, c∈L.core g → c∈L.core h → g=h

end MDScene

