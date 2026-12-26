-- SPDX-License-Identifier: MIT
-- 蛇形环上把 t 个挡牌的必要费用与一个完整公式板相加，得精确的阈值间隔。
import SnakeCount
namespace MDStair.Snake
open ClearRows Parking OptimalSearch Belt.Reversed MDPad
open OptimalSearch.Sliding.Hard (Filled)
set_option maxHeartbeats 1700000
variable {n N t : Nat} {X : Normal n} {R : Ring (sizes n t) N 1} {w : List Pos}

def output (R : Ring (sizes n t) N 1) (X : Normal n) := R.board (group X t)

def localWords (t : Nat) (w : List Pos) (i : Fin (t+1)) :=
  if i.val=0 then w else Rotor.word

def emit (R : Ring (sizes n t) N 1) (w : List Pos) :=
  R.emit (localWords t w) (Belt.indices (t+1))

def strict (X : Normal n) := Walk (RealEdge n) X (Geo.score n X) (rowGoal n)

def aux (t : Nat) (i : Fin (t+1)) : Bool := decide (i.val≠0)

theorem supplied (h : Legal (group X t)) (v : Track X w (rowGoal n))
    (len : w.length=Geo.score n X+2) :
    Track (output R X) (emit R w) (rowGoal N) ∧
      (emit R w).length=Geo.score N (output R X)+2*(t+1) := by
  apply R.supplied (localSteps:=localWords t w) h
  · intro i
    cases i using Fin.cases with
    | zero => exact v
    | succ => exact Rotor.track
  intro i
  cases i using Fin.cases with
  | zero => exact len
  | succ =>
    change Rotor.word.length=Geo.score 3 Rotor.rotor+2
    rw [Rotor.score]; rfl

theorem aux_total (t : Nat) : tally (Belt.indices (t+1)) (aux t)=t := by
  have a (l : List (Fin t)) : tally (l.map Fin.succ) (aux t)=l.length := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      have hint : aux t i.succ=true := by simp [aux]
      unfold tally at *
      rw [List.map_cons,List.map_cons,total,hint,if_pos rfl,ih,List.length_cons]
      omega
  rw [Belt.indices]
  change 0+tally _ _=_
  rw [a,size_indices,Nat.zero_add]

theorem sum (X : Normal n) (t : Nat) : mass (group X t)=Geo.score n X+4*t := by
  let f := fun i => Geo.score (sizes n t i) (group X t i)
  have a (l : List (Fin t)) : total ((l.map Fin.succ).map f)=4*l.length := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      have z : f i.succ=4 := Rotor.score
      rw [List.map_cons,List.map_cons,total,z,ih,List.length_cons]
      omega
  unfold mass
  rw [Belt.indices,List.map_cons,total]
  change Geo.score n X+total (List.map f _)=_
  rw [a,size_indices]

theorem achieve (h : Legal (group X t)) (s : strict X) :
    Walk (RealEdge N) (output R X) (Geo.score N (output R X)+2*t) (rowGoal N) := by
  have sol : Ring.Solves (group X t) (aux t) := by
    intro i
    cases i using Fin.cases with
    | zero => exact s
    | succ =>
      change Walk (RealEdge 3) Rotor.rotor (Geo.score 3 Rotor.rotor+2) (rowGoal 3)
      rw [Rotor.score]
      exact Rotor.track.walk
  have u := Ring.upper R.bare h (Belt.index_fresh _) sol
  rw [aux_total] at u
  exact u

structure Result (R : Ring (sizes n t) N 1) (X : Normal n) (w : List Pos) : Prop where
  full : Filled N (output R X)
  corner_blank : (output R X).2=corner N
  short : ∀ i, Geo.weight (rowGoal N) (output R X) i≤2
  score : Geo.score N (output R X)=R.cells.length+1+(Geo.score n X+4*t)
  backup : Track (output R X) (emit R w) (rowGoal N)
  length : (emit R w).length=Geo.score N (output R X)+2*(t+1)
  yes : strict X → Exact (RealEdge N) (output R X) (rowGoal N) (Geo.score N (output R X)+2*t)
  no : ¬strict X → Exact (RealEdge N) (output R X) (rowGoal N) (Geo.score N (output R X)+2*(t+1))
  threshold : ∀ c, c/2=t →
    ((∃ q, q≤Geo.score N (output R X)+c ∧ Walk (RealEdge N) (output R X) q (rowGoal N)) ↔
      strict X)

theorem finish (R : Ring (sizes n t) N 1) (f : Filled n X) (x : X.2=corner n)
    (u : ∀ i, Geo.weight (rowGoal n) X i≤2) (v : Track X w (rowGoal n))
    (len : w.length=Geo.score n X+2) : Result R X w := by
  have h := legal (t:=t) f x u
  obtain ⟨a,q⟩ := Ring.printed R.bare h (Belt.index_fresh _)
  obtain ⟨backup,length⟩ := supplied (R:=R) h v len
  change Geo.score N (output R X)=R.cells.length+1+mass (group X t) at q
  rw [sum] at q
  refine ⟨a.full,a.blank,a.short,q,backup,length,?_,?_,?_⟩
  · intro s
    refine ⟨achieve h s,?_⟩
    intro k p
    obtain ⟨l,g⟩ := record_walk p
    have low := (account (R:=R) h g).1
    have j := g.finish
    omega
  · intro neg
    constructor
    · exact length ▸ backup.walk
    intro k p
    obtain ⟨l,g⟩ := record_walk p
    have low := mt (account (R:=R) h g).2 neg
    have j := g.finish
    omega
  intro c e
  constructor
  · rintro ⟨k,hk,p⟩
    obtain ⟨l,g⟩ := record_walk p
    have j := g.finish
    exact (account (R:=R) h g).2 (by omega)
  intro s
  refine ⟨_,?_,achieve (R:=R) h s⟩
  omega

#print axioms finish
#print axioms supplied
end MDStair.Snake

