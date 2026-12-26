-- SPDX-License-Identifier: MIT
-- 真子段大小上限为原长减一时，任一可改进的闭角走法都能两次内下降。
-- 本引理不使用归约几何，只要求初末空格相同及显示走法长至少四。
import TileAllGraph
namespace TileNet.Plateau
open Physical TileCharge PuzzleLogic
variable {n : Nat} {β : Pos n} {A : Board n} {w u : List (Pos n)}

theorem two_changes (blank : A β=β) (given : (ordinary β).valid A w) (big : 4≤w.length)
    (ok : (ordinary β).valid A u) (short : u.length<w.length) :
    ∃ v, Band β A w.length v ∧ Change β (w.length-1) w v ∧ Change β (w.length-1) v u := by
  have h := (move_iff blank _).mp given
  have g := (move_iff blank _).mp ok
  have e := h.all_even
  have f := g.all_even
  have low : u.length+2≤w.length := by omega
  cases w with
  | nil => contradiction
  | cons p xs =>
    have v := self_move g (first_edge h)
    refine ⟨p::β::u,⟨⟨_,v⟩,?_⟩,?_,remove_pair _ (by omega) _ _⟩
    · simp only [List.length_cons] at low ⊢
      omega
    refine ⟨1,0,?_,?_,?_,?_,.next _ (.next _ (.none _ _)),at_end h v⟩ <;>
      simp only [List.length_cons] at low big ⊢ <;> omega

theorem existential (blank : A β=β) (given : (ordinary β).valid A w) (big : 4≤w.length) :
    Improve β A w (w.length-1) ↔ ∃ u, (ordinary β).valid A u ∧ u.length<w.length := by
  constructor
  · rintro ⟨u,h,l⟩
    exact ⟨u,h.allowed.1,l⟩
  rintro ⟨u,ok,short⟩
  obtain ⟨v,band,left,right⟩ := two_changes blank given big ok short
  exact ⟨u,.next (.next (.base ⟨given,Nat.le_refl _⟩) band left) ⟨ok,Nat.le_of_lt short⟩ right,short⟩

#print axioms two_changes
#print axioms existential
end TileNet.Plateau

