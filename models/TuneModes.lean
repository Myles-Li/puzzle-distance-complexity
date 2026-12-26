-- SPDX-License-Identifier: MIT
-- 复用旧盘中段投影和蛇形外环投影，允许不耗费额外步数的调节盘。
import TuneBoard
namespace MDFlow.Input.Tune
open ClearRows Parking OptimalSearch Belt.Reversed MDPad MDStair
open OptimalSearch.Sliding.Hard (Filled)
set_option maxHeartbeats 1700000
set_option maxRecDepth 4000
structure Printed where
  n : Nat
  board : Normal n
  word : List Pos

namespace Printed
variable (A : Printed)
def M := Geo.score A.n A.board
def optimal (q : Nat) := Exact (RealEdge A.n) A.board (rowGoal A.n) q

structure Priced (label q : Nat) : Prop where
  full : Filled A.n A.board
  blank : A.board.2=corner A.n
  short : ∀ j, Geo.weight (rowGoal A.n) A.board j≤2
  supplied : Track A.board A.word (rowGoal A.n)
  size : A.word.length=A.M+2*label
  exact : A.optimal (A.M+2*q)
end Printed

namespace Line
variable {k t : Nat} (L : Line k)
theorem positive : 0<L.M := by
  have q := L.facts.2.2.2
  have p := L.far ⟨0,L.pos⟩
  have a := Nat.mul_pos L.pos (show 0<L.D by omega)
  omega
theorem ceiling : L.errors≤k := by
  have h := tally_cap (Belt.indices k) (fun i => (L.atI i).bad)
  rw [size_indices] at h
  exact h
theorem lower_mid {U V : Normal (L.side+t)} {l : List (Number L.side)}
    (p : Middle L.board t k U V l) : L.errors≤l.length := by
  have paint := (Ring.printed L.R.bare L.legal (Belt.index_fresh _)).1
  apply L.R.billOn (fun i => (L.atI i).bad) _ (Belt.index_fresh k) l
  intro i m b
  apply Classical.byContradiction
  intro off
  have safe : (L.R.win i).Quiet k l := fun j mem near => off ⟨j,mem,near⟩
  exact L.stops i b (Window.project (L.legal.full _) (L.legal.blank _) (paint.set m)
    (deep_make L.size L.D L.pos (fun i => (L.atI i).pos) L.far i) safe p)

def frame (t : Nat) : Printed := ⟨L.side+t,pad t L.board,framed L.side t L.word⟩
theorem price_frame (t : Nat) :
    (L.frame t).M=L.M ∧ (L.frame t).Priced (t+L.extra) (t+L.errors) := by
  obtain ⟨f,b,s,_⟩ := L.facts
  have m : (L.frame t).M=L.M := score t L.board
  refine ⟨m,pad_full t f b,rfl,pad_short t L.board _ s,framed_path t f b L.supplied.1,?_,?_⟩
  · rw [m]
    change (framed L.side t L.word).length=_
    rw [framed_size,L.supplied.2]
    omega
  rw [m]
  constructor
  · have h := Ring.upper L.R.bare L.legal (Belt.index_fresh _) L.solves
    rw [show L.M+2*(t+L.errors)=L.M+2*L.errors+2*t by omega]
    exact extend t f b h
  intro q w
  change Walk (RealEdge (L.side+t)) (pad t L.board) q (rowGoal (L.side+t)) at w
  have low : L.M+2*t≤q := (trim f b L.positive w).1
  obtain ⟨j,h⟩ := parity w
  rw [Geo.zero_score,score] at h
  change q+0=L.M+2*j at h
  have eq : q=L.M+2*t+2*(j-t) := by omega
  by_cases c : j-t≤k
  · rw [eq] at w
    obtain ⟨_,_,l,p,y⟩ := middle t f b s c w
    have z := L.lower_mid p
    omega
  have cap := L.ceiling
  omega

structure Expansion {k : Nat} (L : Line k) where
  N : Nat
  t : Nat
  big : 64≤N
  small : 4*L.side≤N
  room : 256*t≤N*N

namespace Expansion
variable {L : Line k} (E : Expansion L)
def outer := Snake.make L.side E.N E.t (by have := L.space; omega) E.big E.small E.room
def print : Printed := ⟨E.N, Snake.output E.outer L.board, Snake.emit E.outer L.word⟩

theorem price :
    E.print.M=Snake.price E.N+L.M+4*E.t ∧ E.print.Priced (E.t+L.extra) (E.t+L.errors) := by
  obtain ⟨f,b,s,_⟩ := L.facts
  have ready : Legal (Snake.group L.board E.t) := Snake.legal f b s
  obtain ⟨out,q⟩ := Ring.printed E.outer.bare ready (Belt.index_fresh _)
  have ok : Snake.Fit L.side E.N := ⟨by have := L.space; omega,E.big,E.small⟩
  have length : E.outer.cells.length+1=Snake.price E.N := Snake.cost ok
  obtain ⟨track,sz⟩ := @Snake.insert_any L.side E.N E.t E.outer L.board L.word
    (2*L.extra) ready L.supplied.1 L.supplied.2
  refine ⟨?_,out.full,out.blank,out.short,track,?_,?_⟩
  · change E.print.M=E.outer.cells.length+1+mass (Snake.group L.board E.t) at q
    rw [q,length,Snake.sum,← Nat.add_assoc]
    rfl
  · rw [show 2*(E.t+L.extra)=2*L.extra+2*E.t by omega]
    exact sz
  exact @Snake.stacked L.side E.t E.N k E.outer L.size L.R L.group (fun i => (L.atI i).bad)
    L.legal ready (Snake.gap _ E.big E.small E.room L.space) L.stops L.solves
end Expansion
#print axioms price_frame
#print axioms Expansion.price
end Line
end MDFlow.Input.Tune
