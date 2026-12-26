/-
SPDX-License-Identifier: MIT
三循环任一最短解的正中央，空格从 (2,2) 出发，依次上、左、下、右。
每一处中间盘还原到该圈起点的方式唯一。
-/
import TinyFence
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
open Geo.Basin.Mark
namespace Geo.Basin.Tiny
set_option maxHeartbeats 1350000
variable {n k l r p R : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}
open Breadth
variable {u v w : Normal n}

def lap1 (x : Normal n) := Belt.next x (1,2)
def lap2 (x : Normal n) := Belt.next (lap1 x) (1,1)
def lap3 (x : Normal n) := Belt.next (lap2 x) (2,1)
def lap4 (x : Normal n) := Belt.next (lap3 x) (2,2)

theorem landed (e : RealEdge n x y) (b : y.2=a) : y=Belt.next x a := by
  rw [←b];exact Prod.ext e.2.2.2.1 rfl

theorem unmoved (e : RealEdge n x y) (pos : x.1 i=a) (off : a≠y.2) : y.1 i=a := by
  rw [e.2.2.2.1]
  simp [scatter,pos,off]

theorem gate (size : 3≤n) (p : Walk (RealEdge n) (tiny n) (D n) x)
    (e : RealEdge n x u) (f : RealEdge n u v) (g : RealEdge n v w) (h : RealEdge n w z)
    (q : Walk (RealEdge n) z (D n) (rowGoal n)) :
    x.2=(2,2) ∧ u=lap1 x ∧ v=lap2 x ∧ w=lap3 x ∧ z=lap4 x := by
  have tail := Walk.cons f (Walk.cons g (Walk.cons h q))
  obtain ⟨center,first,one,left,_,tall⟩ := launch size p e tail
  have high := score_le q
  have a := delta f
  have b := delta g
  have c := delta h
  have ok := goal_full (show 0<n by omega)
  obtain ⟨i,bi⟩ := ok.2 (1,2) (by simp [InBoard];omega) (by simp [rowGoal];omega)
  obtain ⟨j,bj⟩ := ok.2 (1,1) (by simp [InBoard];omega) (by simp [rowGoal];omega)
  obtain ⟨k,bk⟩ := ok.2 (2,1) (by simp [InBoard];omega) (by simp [rowGoal];omega)
  have second : v.2=(1,1) := (force f (by omega) one (bi.trans first.symm)).symm.trans (left _ bi)
  have quiet := intact size p (Nat.le_refl _)
  have atJ : (tiny n).1 j=(2,1) := by rw [arrange];simp only [image,bj];decide
  have atK : (tiny n).1 k=(1,2) := by rw [arrange];simp only [image,bk];decide
  have xj := (quiet j (by rw [atJ,bj];decide)).trans atJ
  have xk := (quiet k (by rw [atK,bk];decide)).trans atK
  have uj := unmoved e xj (by rw [first];decide)
  have uk := (slide e (xk.trans first.symm)).1.trans center
  have vj := unmoved f uj (by rw [second];decide)
  have vk := unmoved f uk (by rw [second];decide)
  have two := lighter f (by omega) one
  have third : w.2=(2,1) := (force g (by omega) two (bj.trans second.symm)).symm.trans vj
  have wk := unmoved g vk (by rw [third];decide)
  have three := lighter g (by omega) two
  have fourth : z.2=(2,2) := (force h (by omega) three (bk.trans third.symm)).symm.trans wk
  have e1 : u=lap1 x := landed e first
  have e2 : v=lap2 x := by rw [lap2,←e1];exact landed f second
  have e3 : w=lap3 x := by rw [lap3,←e2];exact landed g third
  have e4 : z=lap4 x := by rw [lap4,←e3];exact landed h fourth
  exact ⟨center,e1,e2,e3,e4⟩

theorem laps (ok : Filled n x) (center : x.2=(2,2)) :
    RealEdge n x (lap1 x) ∧ RealEdge n (lap1 x) (lap2 x) ∧
      RealEdge n (lap2 x) (lap3 x) ∧ RealEdge n (lap3 x) (lap4 x) := by
  have place := ok.1.blank
  rw [center] at place
  have solid : Belt.Solid n x := ok
  have e := solid.take (show InBoard n (1,2) by simp [InBoard] at place ⊢;omega)
    (by rw [center];unfold Adj;decide)
  have f := e.2.take (show InBoard n (1,1) by simp [InBoard] at place ⊢;omega)
    (by change Adj (1,2) (1,1);unfold Adj;decide)
  have g := f.2.take (show InBoard n (2,1) by simp [InBoard] at place ⊢;omega)
    (by change Adj (1,1) (2,1);unfold Adj;decide)
  have h := g.2.take place (by change Adj (2,1) (2,2);unfold Adj;decide)
  exact ⟨e.1,f.1,g.1,h.1⟩

theorem reverse_one (e : RealEdge n x y) (f : RealEdge n z y) (b : x.2=z.2) : x=z :=
  (landed (edge_rev e) b).trans (landed (edge_rev f) rfl).symm

def summit (x : Normal n) := Ray true (tiny n) x

theorem to_top (big : 3≤n) (h : summit x) :
    Filled n x ∧ x.2=(2,2) ∧ Walk (RealEdge n) (tiny n) (D n) x := by
  obtain ⟨_,home,k,p,len⟩ := h
  have spot := home rfl
  rw [corner big,spot] at len
  have eq : k=D n := by simp only [level,rowGoal,D] at len ⊢;omega
  rw [eq] at p
  exact ⟨walk_full (solved big).1 p,spot,p⟩

theorem injections (big : 3≤n) (a : summit x) (b : summit y) :
    (lap1 x=lap1 y → x=y) ∧ (lap2 x=lap2 y → x=y) ∧ (lap3 x=lap3 y → x=y) := by
  obtain ⟨ox,sx,_⟩ := to_top big a
  obtain ⟨oy,sy,_⟩ := to_top big b
  obtain ⟨ex,fx,gx,_⟩ := laps ox sx
  obtain ⟨ey,fy,gy,_⟩ := laps oy sy
  have a1 (e : lap1 x=lap1 y) := reverse_one ex (e.symm ▸ ey) (sx.trans sy.symm)
  have a2 (e : lap2 x=lap2 y) := a1 (reverse_one fx (e.symm ▸ fy) rfl)
  exact ⟨a1,a2,fun e => a2 (reverse_one gx (e.symm ▸ gy) rfl)⟩

#print axioms gate
#print axioms injections
end Geo.Basin.Tiny
