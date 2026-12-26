-- SPDX-License-Identifier: MIT
-- 内部短带和外桥统一成带级偏双射。
import RibbonBundle
import RibbonLead
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
namespace Weave
open RibbonLayout RibbonLayout.Bridge
variable {X C : Type} {u : FrameSpec X C} {cs : List Nat}
  {p q r s : Tip C} {k l : Lane} {a b : Bool} {x y z : Spot X C}

inductive Strand (u : FrameSpec X C) (cs : List Nat) : Tip C → Tip C → Prop
  | outer {p q : Tip C} (road : Connected u cs p q) : Strand u cs p q
  | inner {i} (hi : i<cs.length) (j : Fin 3) :
    Strand u cs (.cap (.wing i (Core.high j))) (.cap (.wing i (Core.low j)))

theorem high_not_left (i : Nat) (j : Fin 3) :
    ¬eligible (C:=C) true (.cap (.wing i (Core.high j))) := by
  intro e
  change Core.high j=0 at e
  have g := congrArg Fin.val e
  simp [Core.high] at g

theorem low_not_right (i : Nat) (j : Fin 3) :
    ¬eligible (C:=C) false (.cap (.wing i (Core.low j))) := by
  intro e
  change Core.low j=3 at e
  have g := congrArg Fin.val e
  change j.val=3 at g
  omega

theorem Strand.forward (col : OneColumn u.botColumn)
    (f : Strand u cs p q) (g : Strand u cs p r) : q=r := by
  cases f with
  | outer h =>
    cases g with
    | outer h' => exact h.forward col h'
    | inner _ _ => exact False.elim (high_not_left _ _ h.left)
  | @inner i _ j =>
    generalize e : Tip.cap (C:=C) (.wing i (Core.high j))=w at g
    cases g with
    | outer h' => rw [← e] at h'; exact False.elim (high_not_left _ _ h'.left)
    | @inner i' _ j' =>
      have f := Tag.wing.inj (Tip.cap.inj e)
      have a := congrArg Fin.val f.2
      have eq : j=j' := Fin.ext (by simp [Core.high] at a; exact a)
      rw [eq,f.1]

theorem Strand.backward (col : OneColumn u.topColumn) (schedule : Schedule u.columns cs)
    (f : Strand u cs p q) (g : Strand u cs r q) : p=r := by
  cases f with
  | outer h =>
    cases g with
    | outer h' => exact h.backward col schedule h'
    | inner _ _ => exact False.elim (low_not_right _ _ h.right)
  | @inner i _ j =>
    generalize e : Tip.cap (C:=C) (.wing i (Core.low j))=w at g
    cases g with
    | outer h' => rw [← e] at h'; exact False.elim (low_not_right _ _ h'.right)
    | @inner i' _ j' =>
      have f := Tag.wing.inj (Tip.cap.inj e)
      have a := congrArg Fin.val f.2
      have eq : j=j' := Fin.ext a
      rw [eq,f.1]

def openTip (n : Nat) : Tip C → Prop
  | .cap (.frame _) => True
  | .cap (.wing i _) => i<n
  | .pivot i => i<n

theorem open_station {column : Ribbon.Port C → Nat} {m n : Nat}
    (h : (station column p).Valid m n) : openTip n p := by
  cases p with
  | pivot _ => exact h
  | cap z =>
    cases z with
    | frame => exact True.intro
    | wing => exact h

theorem Strand.live (schedule : Schedule u.columns cs) (f : Strand u cs p q) :
    openTip cs.length p ∧ openTip cs.length q := by
  cases f with
  | inner h _ => exact ⟨h,h⟩
  | outer h =>
    have v := target_valid schedule h.valid
    rw [h.goes] at v
    exact ⟨open_station h.valid,open_station v⟩

end Weave
#print axioms Weave.Strand.forward
#print axioms Weave.Strand.backward
#print axioms Weave.Strand.live
