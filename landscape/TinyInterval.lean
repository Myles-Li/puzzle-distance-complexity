/-
SPDX-License-Identifier: MIT
所有最短解经过的盘面分解为五段。到达方格前和离开方格后的两个分支族，
以及在方格上分别完成一、二、三步的三个截面。
-/
import TinyPaths
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
open Geo.Basin.Mark
namespace Geo.Basin.Tiny
set_option maxHeartbeats 1350000
variable {n k l r p R : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}
open Breadth
variable {u v w : Normal n}

def Interval (x : Normal n) :=
  ∃ k l, Walk (RealEdge n) (tiny n) k x ∧ Walk (RealEdge n) x l (rowGoal n) ∧
    k+l=2*D n+4

def At (f : Normal n → Normal n) (y : Normal n) := ∃ x, summit x ∧ f x=y

def Ends (x : Normal n) := Ray false (tiny n) x ∨ Ray false (rowGoal n) x
def Middle (x : Normal n) := At lap1 x ∨ At lap2 x ∨ At lap3 x

theorem prefix_ray (big : 3≤n) (start : x.2=(rowGoal n).2)
    (p : Walk (RealEdge n) x k y) (q : Walk (RealEdge n) y l z)
    (bound : k+l=D n) (endpt : z.2=(2,2)) : Ray false x y := by
  have a := level_upper (reverse_path p)
  have b := level_upper (reverse_path q)
  have eq : level x.2=level z.2+↑(D n) := by
    rw [start,endpt]
    simp only [rowGoal,level,D]
    omega
  have m := measure q (by omega)
  rw [endpt] at m
  exact ⟨⟨m.1,m.2.1⟩,fun h => by contradiction,k,p,by omega⟩

theorem last_anchor (big : 3≤n) (p : Walk (RealEdge n) (tiny n) (D n+4) z)
    (q : Walk (RealEdge n) z (D n) (rowGoal n)) : z.2=(2,2) := by
  cases p with
  | snoc a h =>
    cases a with
    | snoc b g =>
      cases b with
      | snoc c f =>
        cases c with
        | snoc d e =>
          rw [(gate big d e f g h q).2.2.2.2]
          rfl

theorem summit_intro (big : 3≤n) (p : Walk (RealEdge n) (tiny n) (D n) x)
    (center : x.2=(2,2)) : summit x := by
  refine ⟨by rw [center];simp [Quad],fun _ => center,_,p,?_⟩
  rw [center,corner big]
  simp only [rowGoal,level,D]
  omega

theorem interval_cases (big : 3≤n) (h : Interval x) : Ends x ∨ Middle x := by
  obtain ⟨k,l,p,q,total⟩ := h
  by_cases first : k≤D n
  · rw [show l=(D n-k)+(D n+4) by omega] at q
    obtain ⟨u,tail,rest⟩ := break_at q
    obtain ⟨v,e,finish⟩ := ahead rest
    have pre := p.join tail
    rw [show k+(D n-k)=D n by omega] at pre
    exact .inl (.inl (prefix_ray big (corner big) p tail (by omega) (launch big pre e finish).1))
  by_cases last : l≤D n
  · rw [show k=(D n+4)+(D n-l) by omega] at p
    obtain ⟨u,pre,tail⟩ := break_at p
    have rest := tail.join q
    rw [show D n-l+l=D n by omega] at rest
    exact .inl (.inr (prefix_ray big rfl (reverse_path q) (reverse_path tail) (by omega)
      (last_anchor big pre rest)))
  right
  unfold Middle
  have pick : k=D n+1 ∨ k=D n+2 ∨ k=D n+3 := by omega
  rcases pick with a|a|a
  · rw [a] at p
    rw [show l=D n+3 by omega] at q
    cases p with
    | snoc start e =>
      obtain ⟨v,f,b⟩ := ahead q
      obtain ⟨w,g,c⟩ := ahead b
      obtain ⟨z,t,d⟩ := ahead c
      obtain ⟨center,hit,_⟩ := gate big start e f g t d
      exact .inl ⟨_,summit_intro big start center,hit.symm⟩
  · rw [a] at p
    rw [show l=D n+2 by omega] at q
    cases p with
    | snoc b f =>
      cases b with
      | snoc start e =>
        obtain ⟨w,g,c⟩ := ahead q
        obtain ⟨z,t,d⟩ := ahead c
        obtain ⟨center,_,hit,_⟩ := gate big start e f g t d
        exact .inr (.inl ⟨_,summit_intro big start center,hit.symm⟩)
  rw [a] at p
  rw [show l=D n+1 by omega] at q
  cases p with
  | snoc c g =>
    cases c with
    | snoc b f =>
      cases b with
      | snoc start e =>
        obtain ⟨z,t,d⟩ := ahead q
        obtain ⟨center,_,_,hit,_⟩ := gate big start e f g t d
        exact .inr (.inr ⟨_,summit_intro big start center,hit.symm⟩)

theorem along_lap (big : 3≤n) (a : summit x) :
    Interval (lap1 x) ∧ Interval (lap2 x) ∧ Interval (lap3 x) := by
  obtain ⟨ok,pos,p⟩ := to_top big a
  obtain ⟨e,f,g,h⟩ := laps ok pos
  have q := return_lap big p pos
  have x1 := Walk.snoc p e
  have x2 := Walk.snoc x1 f
  have x3 := Walk.snoc x2 g
  have y3 := Walk.cons h q
  have y2 := Walk.cons g y3
  have y1 := Walk.cons f y2
  exact ⟨⟨_,_,x1,y1,by omega⟩,⟨_,_,x2,y2,by omega⟩,⟨_,_,x3,y3,by omega⟩⟩

theorem ends_in (big : 3≤n) (h : Ends x) : Interval x := by
  rcases h with left|right
  · have ok := (solved big).1
    obtain ⟨k,l,u,p,q,spot,len⟩ := extend_ray ok (corner big) left
    have a := p.join q
    have good := walk_full ok a.path
    have step := spin_path good spot
    have tail := a.returning (walk_full good step)
      (fun _ _ e => swap_inj.mp (swap_inj.mp e)) unspin_away
    rw [unspun] at tail
    exact ⟨_,_,p.path,(q.path.join step).join tail,by omega⟩
  have ok := goal_full (show 0<n by omega)
  obtain ⟨k,l,u,p,q,spot,len⟩ := extend_ray ok rfl right
  have a := p.join q
  have good := walk_full ok a.path
  have step := unspin_path good spot
  have tail := a.returning (walk_full good step)
    (fun _ _ e => swap_inj.mp (swap_inj.mp e)) spin_away
  rw [←spun] at tail
  exact ⟨_,_,reverse_path ((q.path.join step).join tail),reverse_path p.path,by omega⟩

theorem interval_iff (big : 3≤n) : Interval x ↔ Ends x ∨ Middle x := by
  refine ⟨interval_cases big,?_⟩
  rintro (h|⟨y,p,rfl⟩|⟨y,p,rfl⟩|⟨y,p,rfl⟩)
  · exact ends_in big h
  · exact (along_lap big p).1
  · exact (along_lap big p).2.1
  exact (along_lap big p).2.2

#print axioms interval_iff
end Geo.Basin.Tiny
