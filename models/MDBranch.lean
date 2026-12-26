-- SPDX-License-Identifier: MIT
-- 端口到纵列的折线。先下移至弯折行，再水平到目标列，最后下移到接线区。
import MDScene
import MDVPiece
namespace MDGrid
open MDScene

structure Fan where
  port : Spot
  bend : Int
  foot : Spot

namespace Fan
variable (s : Fan)

def Good := s.port.2≤s.bend ∧ s.bend<s.foot.2

def covers (p : Spot) : Prop :=
  s.port.2≤p.2 ∧ p.2≤s.foot.2 ∧
  ((p.1=s.port.1 ∧ p.2≤s.bend) ∨
   (p.2=s.bend ∧ ((s.port.1≤p.1 ∧ p.1≤s.foot.1) ∨ (s.foot.1≤p.1 ∧ p.1≤s.port.1))) ∨
   (p.1=s.foot.1 ∧ s.bend≤p.2))

def advance (p : Spot) : Spot :=
  if p.2<s.bend then (p.1,p.2+1)
  else if p.1<s.foot.1 then (p.1+1,p.2)
  else if s.foot.1<p.1 then (p.1-1,p.2)
  else (p.1,p.2+1)

def middle (p : Spot) : Nat → List Spot
  | 0 => []
  | k+1 => s.advance p :: middle (s.advance p) k

def stem := s.middle s.port (MDVisit.md s.port s.foot-1)
def line := s.port :: (s.stem ++ [s.foot])

theorem step_x {x y z t : Int} (h : x<z) :
    MDVisit.md (x+1,y) (z,t)+1=MDVisit.md (x,y) (z,t) := by
  have e : (x+1-z).natAbs + 1=(x-z).natAbs := by omega
  unfold MDVisit.md
  simp only
  omega

theorem step_y {x y z t : Int} (h : y<t) :
    MDVisit.md (x,y+1) (z,t)+1=MDVisit.md (x,y) (z,t) := by
  have e : (y+1-t).natAbs + 1=(y-t).natAbs := by omega
  unfold MDVisit.md
  simp only
  omega

theorem step_neg {x y z t : Int} (h : z<x) :
    MDVisit.md (x-1,y) (z,t)+1=MDVisit.md (x,y) (z,t) := by
  have e : (x-1-z).natAbs + 1=(x-z).natAbs := by omega
  unfold MDVisit.md
  simp only
  omega

theorem advance_ok (p : Spot) (h : s.covers p) (g : s.Good)
    (low : 1≤MDVisit.md p s.foot) :
    adj p (s.advance p) ∧ s.covers (s.advance p) ∧
      MDVisit.md (s.advance p) s.foot+1=MDVisit.md p s.foot := by
  rcases s with ⟨⟨x0,y0⟩,y,⟨x1,y1⟩⟩
  rcases p with ⟨a,b⟩
  simp only [covers] at h
  unfold Good at g
  have ne : a≠x1 ∨ b≠y1 := by
    simp only [MDVisit.md] at low
    omega
  simp only at g
  simp only [advance]
  split <;> try split <;> try split
  all_goals refine ⟨by simp [adj], by simp only [covers]; omega, ?_⟩
  · exact step_y (by omega)
  · exact step_x (by omega)
  · exact step_neg (by omega)
  exact step_y (by omega)

theorem walk (p : Spot) (h : s.covers p) (g : s.Good) (k : Nat)
    (len : MDVisit.md p s.foot=k+1) :
    chain adj p (s.middle p k) s.foot ∧
    Fresh (p :: (s.middle p k ++ [s.foot])) ∧
    ∀ q, q∈p::(s.middle p k ++ [s.foot]) → s.covers q ∧ MDVisit.md q s.foot≤k+1 := by
  induction k generalizing p with
  | zero =>
    have e : adj p s.foot := by unfold adj; unfold MDVisit.md at len; omega
    have ne : p≠s.foot := by
      intro t
      rw [t] at len
      simp [MDVisit.md] at len
    have t : s.covers s.foot := by unfold Good at g; unfold covers; omega
    refine ⟨e,by simp [middle,Fresh,ne],?_⟩
    intro q m
    have eq : q=p ∨ q=s.foot := by simpa [middle] using m
    rcases eq with rfl|rfl
    · exact ⟨h,Nat.le_of_eq len⟩
    exact ⟨t,by simp [MDVisit.md]⟩
  | succ k ih =>
    obtain ⟨step,ok,lt⟩ := s.advance_ok p h g (by omega)
    obtain ⟨chain',fr,bound⟩ := ih _ ok (by omega)
    refine ⟨⟨step,chain'⟩,⟨?_,fr⟩,?_⟩
    · intro m
      have a := (bound p m).2
      omega
    intro q m
    rcases List.mem_cons.mp m with rfl|later
    · exact ⟨h,Nat.le_of_eq len⟩
    have t := bound _ later
    exact ⟨t.1,Nat.le.step t.2⟩

theorem ready (g : s.Good) :
    chain adj s.port s.stem s.foot ∧ Fresh s.line ∧ ∀ p, p∈s.line → s.covers p := by
  have r := s.walk s.port (by unfold covers; unfold Good at g; omega) g
    (MDVisit.md s.port s.foot-1) (by unfold Good at g; unfold MDVisit.md; omega)
  exact ⟨r.1,r.2.1,fun p m => (r.2.2 p m).1⟩

#print axioms ready
end Fan
end MDGrid



