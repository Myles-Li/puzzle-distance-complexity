-- SPDX-License-Identifier: MIT
-- 一般角格拼图上的真子路重写图。只读首步与末步两个布尔值即可判断最短路径是否一步相连。
import TileDouble
namespace TileNet.Ends
open Physical TileCharge PuzzleLogic Plateau Separation Tie
variable {n : Nat} {β p q : Pos n} {A B : Board n} {w u v : List (Pos n)} {k : Nat}

def key : List (Pos n) → Bool
  | _::q::_ => decide (emb (turn q)=sideStep true)
  | _ => false

def front (β : Pos n) (w : List (Pos n)) := key (β::w)
def back (β : Pos n) (w : List (Pos n)) := key (β::w).reverse

theorem key_step (c : Corner β) (e : Adj (emb β) (emb p)) (s : List (Pos n)) :
    atSide (key (β::p::s)) p := by
  by_cases eq : emb (turn p)=sideStep true
  · simp [key,eq,atSide]
  have h : atSide false p := forced (i:=false) c e eq
  simp only [key,decide_eq_false eq]
  exact h

theorem common_key (pos : 0<k) (h : Same (k+1) (β::u) (β::v)) :
    key (β::u)=key (β::v) := by
  cases k with
  | zero => contradiction
  | succ k => cases same_tail h; rfl

theorem key_common (c : Corner β) (x : Walk β A β u B β) (y : Walk β A β v B β)
    (a : 0<u.length) (b : 0<v.length) (eq : key (β::u)=key (β::v)) :
    Same 2 (β::u) (β::v) := by
  cases u with
  | nil => contradiction
  | cons p s =>
    cases v with
    | nil => contradiction
    | cons q t =>
      have e := key_step c (first_edge x) s
      have f := key_step c (first_edge y) t
      rw [eq] at e
      have ne := one_side e f
      subst q
      exact .next _ (.next _ (.none _ _))

theorem contacts (c : Corner β) (b : A β=β)
    (l : Optimal (ordinary β) A u) (r : Optimal (ordinary β) A v) (pos : 0<u.length) :
    Edge β u v ↔ front β u=front β v ∨ back β u=back β v := by
  have len := length_eq l r
  have x := (move_iff b _).mp l.1
  have y := (move_iff b _).mp r.1
  obtain ⟨s,g,es,_⟩ := x.reverse
  obtain ⟨t,h,et,_⟩ := y.reverse
  simp only [back,front,Edge,Plateau.Change,←es,←et]
  constructor
  · rintro ⟨a,d,_,_,size,_,left,right⟩
    by_cases p : 0<a
    · exact .inl (common_key p left)
    exact .inr (common_key (by omega) right)
  intro match'
  rcases match' with head|tail
  · refine ⟨1,0,by omega,by omega,by omega,by omega,?_,.next _ (.none _ _)⟩
    exact key_common c x y pos (by omega) head
  have j := congrArg List.length es
  have k := congrArg List.length et
  simp only [List.length_cons,List.length_reverse] at j k
  exact ⟨0,1,by omega,by omega,by omega,by omega,.next _ (.none _ _),
    key_common c g h (by omega) (by omega) tail⟩

#print axioms contacts
end TileNet.Ends


