-- SPDX-License-Identifier: MIT
-- 最短解上的一次替换：可改写任意真连续段。对平局盘，两个最短解相邻当且仅当属于同一侧。
import TileEqualBoard
namespace TileNet.Tie
open Physical TileCharge PuzzleLogic Separation Plateau
variable {n : Nat} {β p q : Pos n} {A B : Board n} {w u v : List (Pos n)} {H : Prop} {i j : Bool}

def Edge (β : Pos n) (u v : List (Pos n)) := Change β (u.length-1) u v

def Connected (β : Pos n) (A : Board n) (u v : List (Pos n)) :=
  Plateau.Reach u (Optimal (ordinary β) A) (Edge β) v

theorem length_eq (x : Optimal (ordinary β) A u) (y : Optimal (ordinary β) A v) :
    u.length=v.length := Nat.le_antisymm (x.2.2 _ y.1) (y.2.2 _ x.1)

theorem Primary.long (h : Primary β A w H) (ok : Optimal (ordinary β) A u) :
    2≤u.length := (length_eq h.best ok) ▸ h.length.1

theorem first (h : Walk β A β u B β) (c : Corner β) (pos : 2≤u.length)
    (piece : Side β u i) : ∃ p s, u=p::s ∧ atSide i p := by
  cases u with
  | nil => contradiction
  | cons p s => exact ⟨p,s,rfl,forced c (first_edge h) (piece p (by simp))⟩

theorem primary_same (x : atSide i p) (y : atSide j p) : i=j := by
  have eq := x.symm.trans y
  cases i <;> cases j <;> first | rfl | contradiction

theorem Primary.unique (h : Primary β A w H) (ok : Optimal (ordinary β) A u)
    (left : Side β u i) (right : Side β u j) : i=j := by
  have path := (move_iff h.blank _).mp ok.1
  obtain ⟨p,a,e,x⟩ := first path h.corner (h.long ok) left
  obtain ⟨q,b,g,y⟩ := first path h.corner (h.long ok) right
  have t := (List.cons.inj (e.symm.trans g)).1
  subst q
  exact primary_same x y

theorem shared_direction {a : Nat} (pos : 0<a) (c : Corner β)
    (g : Walk β A β u B β) (h : Walk β A β v B β) (l : Side β u i) (r : Side β v j)
    (s : Same (a+1) (β::u) (β::v)) : i=j := by
  cases a with
  | zero => contradiction
  | succ a =>
    cases same_tail s with
    | next p _ =>
      exact primary_same (forced c (first_edge g) (l p (by simp)))
        (forced c (first_edge h) (r p (by simp)))

theorem reverse_side (eq : β::v=(β::u).reverse) (h : Side β u i) : Side β v i := by
  intro p m
  rw [eq,back_mem] at m
  exact h p m

theorem Primary.edge (d : Primary β A w H)
    (best : Optimal (ordinary β) A u) (alt : Optimal (ordinary β) A v)
    (l : Side β u i) (r : Side β v j) : Edge β u v ↔ i=j := by
  have g := (move_iff d.blank _).mp best.1
  have h := (move_iff d.blank _).mp alt.1
  have pos := d.long best
  have len := length_eq best alt
  constructor
  · rintro ⟨a,b,_,_,size,_,start,finish⟩
    by_cases pre : 0<a
    · exact shared_direction pre d.corner g h l r start
    obtain ⟨x,rx,ex,_⟩ := g.reverse
    obtain ⟨y,ry,ey,_⟩ := h.reverse
    rw [←ex,←ey] at finish
    exact shared_direction (by omega) d.corner rx ry (reverse_side ex l) (reverse_side ey r) finish
  intro eq
  subst j
  obtain ⟨p,s,e,x⟩ := first g d.corner pos l
  obtain ⟨q,t,f,y⟩ := first h d.corner (d.long alt) r
  have same := one_side x y
  subst q
  refine ⟨1,0,by omega,by omega,by omega,by omega,?_,at_end g h⟩
  rw [e,f]
  exact .next _ (.next _ (.none _ _))

#print axioms Primary.edge
end TileNet.Tie

