-- SPDX-License-Identifier: MIT
-- 保留原解的第一步，改写余下 L−1 步为“退回后接最短解”，再删除开头两步。给出恰好的阈值。
import TilePreserve
namespace TileNet.Plateau
open Physical TileCharge PuzzleLogic Separation
variable {n : Nat} {β p q : Pos n} {A : Board n} {w u v : List (Pos n)} {H : Prop} {k : Nat}

theorem hold {T : Type} (s t : List T) : Same s.length (s++t) s := by
  induction s with
  | nil => exact .none _ _
  | cons x s ih => exact .next _ ih

theorem self_move (h : Walk β A β u id β) (edge : Adj (emb β) (emb p)) :
    Walk β A β (p::β::u) id β := by
  refine .step (walkStarts h) edge (.step (by simp [trade,walkStarts h]; intro eq; rw [eq]; exact walkStarts h) (other_way edge) ?_)
  rw [trade_back]
  exact h

theorem at_end (l : Walk β A β w id β) (r : Walk β A β u id β) :
    Same 1 (β::w).reverse (β::u).reverse := by
  obtain ⟨_,_,eq,_⟩ := l.reverse
  obtain ⟨_,_,e,_⟩ := r.reverse
  rw [←eq,←e]
  exact .next _ (.none _ _)

theorem remove_pair (k : Nat) (ok : 2≤k) (u : List (Pos n)) (v : Pos n) :
    Change β k (v::β::u) u := by
  refine ⟨0,u.length,?_,?_,?_,?_,.next _ (.none _ _),?_⟩
  · simp only [List.length_cons]; omega
  · omega
  · simp only [List.length_cons]; omega
  · omega
  have eq : β::v::β::u=[β,v]++(β::u) := rfl
  rw [eq,List.reverse_append]
  have c := hold (β::u).reverse [β,v].reverse
  rw [List.length_reverse,List.length_cons] at c
  exact c

theorem Cut.rewrite (c : Cut β A w H) (high : 6≤w.length) (long : w.length≤k+1)
    (good : (ordinary β).valid A u) (short : u.length<w.length) :
    Reach w (Band β A w.length) (Change β k) u := by
  have base := (move_iff c.spec.blank _).mp c.spec.solution
  have cheaper := (move_iff c.spec.blank _).mp good
  have gap := (c.spec.gap _ good short).1
  cases w with
  | nil => contradiction
  | cons p xs =>
    have edge := first_edge base
    have stay := self_move cheaper edge
    have initial : Band β A (p::xs).length (p::xs) := ⟨c.spec.solution,Nat.le_refl _⟩
    have mid : Band β A (p::xs).length (p::β::u) := by
      exact ⟨⟨_,stay⟩,by simp only [List.length_cons] at gap ⊢; omega⟩
    have swap : Change β k (p::xs) (p::β::u) := by
      refine ⟨1,0,?_,?_,?_,?_,.next _ (.next _ (.none _ _)),at_end base stay⟩ <;>
        simp only [List.length_cons] at gap high long ⊢ <;> omega
    exact .next (.next (.base initial) mid swap) ⟨good,Nat.le_of_lt short⟩
      (remove_pair k (by omega) _ _)

def Improve (β : Pos n) (A : Board n) (w : List (Pos n)) (k : Nat) :=
  ∃ u, Reach w (Band β A w.length) (Change β k) u ∧ u.length<w.length

theorem Cut.sharp (c : Cut β A w H) (high : 6≤w.length) (k : Nat) :
    Improve β A w k ↔ H ∧ w.length≤k+1 := by
  constructor
  · rintro ⟨u,trail,short⟩
    have good := trail.allowed.1
    have gap := (c.spec.gap _ good short).1
    refine ⟨c.spec.within.mp ⟨u,good,by change u.length≤_; omega⟩,?_⟩
    by_cases long : w.length≤k+1
    · exact long
    have eq := c.edit high (by omega) trail
    omega
  rintro ⟨yes,long⟩
  obtain ⟨u,legal,len⟩ := c.spec.within.mpr yes
  change u.length≤_ at len
  have short : u.length<w.length := by omega
  exact ⟨u,c.rewrite high long legal short,short⟩

#print axioms Cut.rewrite
#print axioms Cut.sharp
end TileNet.Plateau



