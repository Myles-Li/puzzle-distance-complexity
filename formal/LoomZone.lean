-- SPDX-License-Identifier: MIT
import LoomTravel

open Belt ClearRows Parking OptimalSearch
namespace Loom
variable {a L R u w c : Int} {t r : Nat} {v : XY}

def Loose (a : Int) (v : XY) :=
  a-1 ≤ v.1 ∧ v.1 ≤ a+1 ∧ 1≤v.2 ∧ (v.2=1 → v.1=a)

theorem loose_in (_l : 1<L) (e : Zone a v) : Loose a (Belt.push a 1 1 L v) := by
  rcases v with ⟨x,y⟩
  simp only [Zone] at e
  simp only [Belt.push,Along,Loose]
  split <;> omega

theorem loose_out (l : 1<L) (e : Loose a v) : Zone a (Belt.push a (-1) L 1 v) := by
  rcases v with ⟨x,y⟩
  simp only [Loose] at e
  simp [Belt.push,Along,Zone]
  split <;> omega

theorem loose_pair (h : Room u w c) (l : 1<u) (e : Loose a v) :
    Loose a (pair a u w c v) := by
  rcases v with ⟨x,y⟩
  have lo := h.left
  have hi := h.right
  simp only [Loose] at e
  rcases (show x=a ∨ x=a-1 ∨ x=a+1 by omega) with rfl|rfl|rfl
  · rw [pair_a h]
    unfold Loose
    repeat first | omega | split
  · rw [pair_c h]
    unfold Loose
    repeat first | omega | split
  · rw [pair_b h]
    unfold Loose
    repeat first | omega | split

theorem loose_sim (s : Scale L R r) (p : Pick r) (l : 1<L) (e : Loose a v)
    (g : t≤31*r) : Loose a (sim a L R p t v) := by
  induction t with
  | zero => rwa [sim_zero]
  | succ t ih =>
    rw [sim_next]
    exact loose_pair (s.fits p g) (by omega) (ih (by omega))

def checkpoint (a L R : Int) (p : Pick r) (t : Nat) (v : XY) :=
  sim a L R p t (Belt.push a 1 1 L v)

def seal (a L R : Int) (p : Pick r) (t : Nat) (v : XY) :=
  if Zone a v then Belt.push a (-1) (L+2*t) 1 (checkpoint a L R p t v) else v

theorem seal_off (a L R : Int) (p : Pick r) (t : Nat) (v : XY) (h : ¬Zone a v) :
    seal a L R p t v=v := if_neg h

theorem seal_keep (s : Scale L R r) (p : Pick r) (l : 1<L) (z : Zone a v)
    (g : t≤31*r) : Zone a (seal a L R p t v) := by
  rw [seal,if_pos z]
  exact loose_out (by omega) (loose_sim s p l (loose_in l z) g)

theorem inside_board (s : Scale L R r) (l : 1<L) (z : Inside a L r v) :
    Zone a v ∧ v.2≤R ∧ L<v.2 := by
  have := s.wide
  have := s.large
  unfold Zone Inside at *
  omega

theorem visible (s : Scale L R r) (l : 1<L) (p : Pick r) (z : Inside a L r v) :
    seal a L R p r v=sim a L R p r v := by
  obtain ⟨u,_,k⟩ := inside_board s l z
  have first : Belt.push a 1 1 L v=v := by apply Belt.push_off; unfold Along; omega
  rw [seal,if_pos u,checkpoint,first]
  have := sim_inside s p (t:=r) (by omega) z
  apply Belt.push_off
  unfold Along
  omega

theorem uncross (a u : Int) {v : XY} (h : v≠(a,u)) :
    Belt.push a 1 1 u (Belt.push a (-1) u 1 v)=v := by
  obtain ⟨x,y⟩ := v
  simp [Belt.push,Along] at *
  repeat first | rfl | omega | (apply Prod.ext <;> simp only <;> omega) | split

theorem passthrough {v : XY} (h : ¬Zone a v) (ne : v≠(a,1)) (L : Int) :
    Belt.push a 1 1 L v = v ∧ Belt.push a (-1) L 1 v=v := by
  obtain ⟨x,y⟩ := v
  simp only [Zone,Ne,Prod.mk.injEq] at *
  constructor <;> apply Belt.push_off <;> simp [Along] <;> omega

theorem unlocked (s : Scale L R r) (l : 1<L) (p : Pick r) {v : XY}
    (z : ¬Zone a v) (ne : v≠(a,1)) (k : t≤31*r) :
    checkpoint a L R p t v=v := by
  rw [checkpoint,(passthrough z ne L).1,s.still p l z k]

#print axioms seal_keep
#print axioms visible
end Loom

