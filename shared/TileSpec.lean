-- SPDX-License-Identifier: MIT
import Coarse

/-!
把布线分成方片。每片内部的格子为 0..64，拼接时只需给相对的端口添加一条单位边。
坐标按水平、竖直排列。片间接口占用局部坐标 20,28,36,44，沿全局坐标递增。
原点与肘点间的特殊对角线由装配者统一加入，方片自身只含通常格边。
-/
namespace Tiles
open Coarse TileCharge

structure Port where
  axis : Bool
  hi : Bool
  lane : Fin 4
  deriving DecidableEq

def Port.flip (p : Port) : Port := ⟨p.axis,!p.hi,p.lane⟩
def Port.foot (p : Port) : Cell :=
  let t : Int := 20+8*(p.lane.val:Int)
  let f : Int := if p.hi then 64 else 0
  if p.axis then (t,f) else (f,t)
def Port.neighbor (p : Port) (b : Cell) : Cell :=
  let t : Int := if p.hi then 1 else -1
  if p.axis then (b.1,b.2+t) else (b.1+t,b.2)

def origin (b : Cell) (p : Cell) : Cell := (65*b.1+p.1,65*b.2+p.2)
def Local (p : Cell) := 0≤p.1 ∧ p.1≤64 ∧ 0≤p.2 ∧ p.2≤64
def Indoor (p : Cell) := 0<p.1 ∧ p.1<64 ∧ 0<p.2 ∧ p.2<64
def InRange (m : Int) (b : Cell) := 0≤b.1 ∧ b.1<m ∧ 0≤b.2 ∧ b.2<m

-- b 是片号，i 是该片内部的线条号，同一根长管对应许多片内线条。
structure Map where
  link : Cell → Nat → Cell → Cell → Prop
  label : Cell → Nat → Nat
  lead : Cell → Port → Option Nat
  real : Nat → Prop
  box : Nat → Cell
  hub : Nat → Fork

namespace Map
def Touch (a : Map) (b : Cell) (i : Nat) (p q : Cell) :=
  a.link b i p q ∨ a.link b i q p
def Used (a : Map) (b : Cell) (i : Nat) := ∃ p q, a.Touch b i p q
def Incident (a : Map) (b p : Cell) := ∃ v, a.real v ∧ a.box v=b ∧ (a.hub v).pos=p
def Free (a : Map) (b p : Cell) :=
  ¬a.Incident b p ∧ (b=source → p≠source ∧ p≠elbow)

-- 在线条上沿任一内部点延拓。端口自身不是交口。
def SegmentClosed (a : Map) (b : Cell) (i : Nat) (F : Cell → Cell → Prop) :=
  (∀ p q, a.Touch b i p q → F p q → F q p) ∧
  ∀ p q r, a.Free b p → a.Touch b i p q → a.Touch b i p r → F p q → F p r

def Closed (a : Map) (j : Nat) (F : Cell → Nat → Prop) :=
  ∀ b i p k, a.label b i = j → a.lead b p = some i →
    a.lead (p.neighbor b) p.flip = some k → F b i → F (p.neighbor b) k

def Ray (a : Map) (p : Cell) (t : Bool) (i : Nat) :=
  a.Touch source i p (if t then southOf p else eastOf p)
def Seed (a : Map) (p : Cell) (t : Bool) (j : Nat) := ∃ i, a.Ray p t i ∧ a.label source i = j

structure Verified (a : Map) (m : Int) (P : Nat) (Q : Bool → Nat) : Prop where
  shape : ∀ b i p q, a.Touch b i p q → InRange m b ∧ Local p ∧ Adj p q
  owner : ∀ b i k p q, a.Touch b i p q → a.Touch b k p q → i=k
  meet : ∀ b i k p q r, a.Touch b i p q → a.Touch b k p r → a.label b i≠a.label b k →
    (b=source ∧ p=source) ∨ a.Incident b p
  inside : ∀ v, a.real v → InRange m (a.box v) ∧ Indoor (a.hub v).pos ∧
    (a.box v=source → (a.hub v).pos≠elbow)
  unique : ∀ v w, a.real v → a.real w → a.box v=a.box w → (a.hub v).pos=(a.hub w).pos → v=w
  pin : ∀ v, a.real v → ∀ q j, (a.hub v).pin q j ↔
    ∃ i, a.Touch (a.box v) i (a.hub v).pos q ∧ a.label (a.box v) i=j

  start : ∀ i q, a.Touch source i source q →
    (q=east ∧ a.label source i=Q false) ∨ (q=south ∧ a.label source i=Q true)
  bend : ∀ i q, a.Touch source i elbow q →
    (q=eastOf elbow ∨ q=southOf elbow) ∧ a.label source i=P
  root : ∀ t, a.Seed source t (Q t) ∧ a.Seed elbow t P
  term : ∀ b p i, a.lead b p=some i → (∃ q, a.Touch b i p.foot q) ∧
    ∀ k q, a.Touch b k p.foot q → k=i
  paired : ∀ b p i, a.lead b p=some i →
    ∃ k, a.lead (p.neighbor b) p.flip=some k ∧ a.label b i = a.label (p.neighbor b) k
  through : ∀ b i F, a.SegmentClosed b i F →
    (∃ p q, a.Touch b i p q ∧ F p q) → ∀ p q, a.Touch b i p q → F p q

structure Fibers (a : Map) (P : Nat) (Q : Bool → Nat) (rest : List Nat) : Prop where
  plain : ∀ j, j∈rest → ∃ b i, a.Used b i ∧ a.label b i=j
  connected : ∀ j, j∈rest → ∀ F, a.Closed j F →
    (∃ b i, a.Used b i ∧ a.label b i=j ∧ F b i) →
    ∀ b i, a.Used b i → a.label b i=j → F b i
  center : ∀ F, a.Closed P F → (∀ t i, a.Ray elbow t i → F source i) →
    ∀ b i, a.Used b i → a.label b i=P → F b i
  tails : ∀ t F, a.Closed (Q t) F → (∀ i, a.Ray source t i → F source i) →
    ∀ b i, a.Used b i → a.label b i=Q t → F b i

end Map
end Tiles

