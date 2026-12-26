-- SPDX-License-Identifier: MIT
import TileCharge
import Contact

/-!
双端头的粗格布线声明。仅登记未放大前的整数点、单位边所属管号和四口信息。
线段无方向限制，用 At 读关联关系。唯一的特殊单位为从 (0,0) 到 (1,1)
的双对角阶梯，它表示 P 同一根管的两条折返臂，不额外增加管号。
-/
namespace Coarse
open TileCharge

def source : Cell := (0,0)
def elbow : Cell := (1,1)
def east : Cell := (1,0)
def south : Cell := (0,1)
def westOf (p : Cell) : Cell := (p.1-1,p.2)
def eastOf (p : Cell) : Cell := (p.1+1,p.2)
def northOf (p : Cell) : Cell := (p.1,p.2-1)
def southOf (p : Cell) : Cell := (p.1,p.2+1)

structure Fork where
  pos : Cell
  w : Nat
  e : Nat
  n : Nat
  s : Nat

def Fork.ids (p : Fork) := [p.w,p.e,p.n,p.s]
def Fork.pin (p : Fork) (q : Cell) (j : Nat) :=
  (q = westOf p.pos ∧ j = p.w) ∨ (q = eastOf p.pos ∧ j = p.e) ∨
  (q = northOf p.pos ∧ j = p.n) ∨ (q = southOf p.pos ∧ j = p.s)

structure Drawing where
  wire : Cell → Cell → Nat → Prop
  real : Nat → Prop
  fork : Nat → Fork

def Drawing.At (a : Drawing) (p q : Cell) (j : Nat) :=
  a.wire p q j ∨ a.wire q p j

def NearStart (P : Nat) (Q : Bool → Nat) (q : Cell) (j : Nat) :=
  (q = elbow ∧ j = P) ∨ (q = east ∧ j = Q false) ∨ (q = south ∧ j = Q true)

structure Valid (a : Drawing) (P : Nat) (Q : Bool → Nat) (g : Junction.Net) : Prop where
  shape : ∀ p q j, a.At p q j → Adj p q ∨
    (p = source ∧ q = elbow) ∨ (q = source ∧ p = elbow)
  owner : ∀ p q j k, a.At p q j → a.At p q k → j = k
  meet : ∀ p q r j k, a.At p q j → a.At p r k → j ≠ k →
    p = source ∨ ∃ v, a.real v ∧ (a.fork v).pos = p
  start : ∀ q j, a.At source q j → NearStart P Q q j
  pin : ∀ v, a.real v → ∀ q j, a.At (a.fork v).pos q j → (a.fork v).pin q j
  unique : ∀ v u, a.real v → a.real u → (a.fork v).pos = (a.fork u).pos → v = u
  off : ∀ v, a.real v → (a.fork v).pos ≠ source ∧ (a.fork v).pos ≠ elbow
  ids : ∀ v, a.real v → Junction.distinct (a.fork v).ids
  count : ∀ v, a.real v → (g.legs v).length = 4
  distinct : ∀ v, a.real v → Junction.distinct (g.legs v)
  list : ∀ v, a.real v → ∀ j, j ∈ g.legs v ↔ j ∈ (a.fork v).ids
  identify : ∀ v w, a.real v → g.legs v = g.legs w → v = w
  free : ∀ v, a.real v → g.weight v = 0
  joint : ∀ v, a.real v → ∀ i, Q i ∈ g.legs v → P ∈ g.legs v

#print axioms Drawing.At
#print axioms Valid

end Coarse
