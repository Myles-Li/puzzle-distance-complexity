-- SPDX-License-Identifier: MIT
-- 无最优承诺。正证据给等长且首末均异的解，反证据给更短解或等长混合方向解。
-- 每份候选均不长于显示的步表，至多两次检查外加两端读取。
import TileMixed
namespace TileNet.Ends
open Physical TileCharge PuzzleLogic Plateau Separation Tie
variable {n : Nat} {β : Pos n} {A : Board n} {w u v : List (Pos n)}

def Positive (β : Pos n) (A : Board n) (w : List (Pos n)) :=
  Corner β ∧ A β=β ∧ (ordinary β).valid A w ∧
    ∃ u, (ordinary β).valid A u ∧ u.length=w.length ∧ Opposite β w u

def Negative (β : Pos n) (A : Board n) (w : List (Pos n)) :=
  ∃ u, (ordinary β).valid A u ∧
    (u.length<w.length ∨ (u.length=w.length ∧ Mixed β w u))

def Question (β : Pos n) (A : Board n) (w : List (Pos n)) :=
  Corner β ∧ A β=β ∧ Double.Locked β A w

theorem inherits (best : Optimal (ordinary β) A w) (good : (ordinary β).valid A u)
    (size : u.length=w.length) : Optimal (ordinary β) A u := by
  refine ⟨good,⟨_,good,Nat.le_refl _⟩,?_⟩
  intro x legal
  change u.length≤x.length
  rw [size]
  exact best.2.2 _ legal

theorem nonempty (e : u.length=w.length) (ne : w≠u) : 0<w.length := by
  cases w <;> cases u <;> simp at e ne ⊢

theorem criterion : Question β A w ↔ Positive β A w ∧ ¬Negative β A w := by
  constructor
  · rintro ⟨c,b,best,u,last,no⟩
    have len := length_eq last best
    have pos := nonempty len (fun e => no (by subst u; exact Plateau.Reach.base best))
    have k := connected_iff c b pos best last
    have reject : ¬ (front β w=front β u ∨ back β w=back β u) :=
      fun t => no (k.mpr (.inl ((contacts c b best last pos).mpr t)))
    refine ⟨⟨c,b,best.1,u,last.1,len,fun x => reject (.inl x),fun x => reject (.inr x)⟩,?_⟩
    rintro ⟨v,legal,short|⟨size,mix⟩⟩
    · exact Nat.not_lt_of_le (best.2.2 v legal) short
    exact no (k.mpr (.inr ⟨_,inherits best legal size,mix⟩))
  rintro ⟨⟨c,b,good,u,valid,len,opp⟩,no⟩
  have best : Optimal (ordinary β) A w :=
    ⟨good,⟨_,good,Nat.le_refl _⟩,fun v h => Nat.le_of_not_lt (fun l => no ⟨v,h,.inl l⟩)⟩
  have last := inherits best valid len
  have pos := nonempty len (fun e => opp.1 (congrArg (front β) e))
  refine ⟨c,b,best,u,last,?_⟩
  intro hit
  rcases (connected_iff c b pos best last).mp hit with edge|⟨v,ok,mix⟩
  · exact ((contacts c b best last pos).mp edge).elim opp.1 opp.2
  exact no ⟨_,ok.1,.inr ⟨length_eq ok best,mix⟩⟩

theorem bounded_negative (h : Negative β A w) :
    ∃ u, (ordinary β).valid A u ∧ u.length≤w.length ∧
      (u.length<w.length ∨ Mixed β w u) := by
  obtain ⟨u,ok,t|⟨e,m⟩⟩ := h
  · exact ⟨u,ok,Nat.le_of_lt t,.inl t⟩
  exact ⟨u,ok,Nat.le_of_eq e,.inr m⟩

#print axioms criterion
#print axioms bounded_negative
end TileNet.Ends

namespace TileNet.Double
open Physical TileCharge PuzzleLogic
variable {I : Type} [DecidableEq I] (f g : Form I)

theorem combined :
    let r := (puzzle f g).restore
    (Ends.Question r.blank r.board r.path ↔ (∃ x, sat f x) ∧ ¬∃ x, sat g x) ∧
    (Ends.Question r.blank r.board r.path ↔
      Ends.Positive r.blank r.board r.path ∧ ¬Ends.Negative r.blank r.board r.path) := by
  have h := review f g
  exact ⟨⟨fun x => h.locked.mp x.2.2,
    fun ok => ⟨h.valid.1.corner,h.valid.1.blank,h.locked.mpr ok⟩⟩,Ends.criterion⟩

#print axioms combined
end TileNet.Double

