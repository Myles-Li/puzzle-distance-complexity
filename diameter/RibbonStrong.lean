-- SPDX-License-Identifier: MIT
-- 全部可选弧都参与时的强连通。即使原公式无解，几何编号仍必为单射。
import RibbonStretch
namespace Weave
open ArcNet Wire Site Marked
variable {X C A B : Type}

def Strong (g : Network A) := ∀ P : A → Prop,
  (∀ e, P e.1 → P (g.send e).1) → ∀ x y, P x → P y

open Bosboom Main Node in
theorem strong_base (o : Order X C) : Strong (base o) := by
  intro P step x y a
  have move (v : Main X C) (h : P (main v)) : P (main (o.next v)) := by
    cases v <;> exact step (_,false) h
  have first : ∃ u, P (main u) := by
    cases x with
    | main u => exact ⟨u,a⟩
    | aux j t => exact ⟨o.next (.seg j t),step (aux j t,true) a⟩
  obtain ⟨u,hu⟩ := first
  have go (v : Main X C) : P (main v) :=
    DirectedTRVB.propagate (P := fun w => P (main w)) move (o.reach u v) hu
  cases y with
  | main v => exact go v
  | aux j t =>
    have h : P (aux j (pred (succ t))) := step (main (seg j (succ t)),true) (go _)
    rw [prev_next] at h
    exact h

theorem strong_tie [DecidableEq A] {g : Network A} (h : Strong g) (p : Pair A) :
    Strong (Wire.add g p) := by
  intro P step x y a
  have climb (b : P bot) : P top :=
    step (high,true) (step (low,true) (step (bot,true) b))
  have drop (t : P top) : P bot :=
    step (low,false) (step (high,false) (step (top,false) t))
  have enter (e : Arc A) (b : P (old e.1)) : P (Wire.send g p (prior e)).1 :=
    step (prior e) b
  have along (e : Arc A) (b : P (old e.1)) : P (old (g.send e).1) := by
    have q := enter e b
    rw [send_prior] at q
    split at q
    · subst e; exact step (top,true) (climb q)
    split at q
    · subst e; exact step (bot,false) (drop q)
    exact q
  have first : ∃ u, P (old u) := by
    cases x with
    | old u => exact ⟨u,a⟩
    | top => exact ⟨_,step (top,true) a⟩
    | high => exact ⟨_,step (top,true) (step (high,true) a)⟩
    | low => exact ⟨_,step (bot,false) (step (low,false) a)⟩
    | bot => exact ⟨_,step (bot,false) a⟩
  obtain ⟨u,hu⟩ := first
  have go := fun v => h (fun t => P (old t)) along u v hu
  have b := enter p.a (go _)
  rw [send_prior,if_pos rfl] at b
  cases y with
  | old v => exact go v
  | top => exact climb b
  | high => exact step (low,true) (step (bot,true) b)
  | low => exact step (bot,true) b
  | bot => exact b

open Fork in
theorem strong_cross {g : Network (Site A)} (h : Strong g) : Strong (column g) := by
  intro P step x y a
  have through (r : Row) (pr : P (Ribbon.upstream r)) : P (slot (site r)) := by
    have k := step (Ribbon.upstream r,false) pr
    rw [Ribbon.double] at k
    exact k
  have advance (v : Site A) (pv : P (flipRow (old v))) : P (slot v) := by
    cases v with
    | old u => exact pv
    | top => exact through .r0 pv
    | high => exact through .r1 pv
    | low => exact through .r2 pv
    | bot => exact through .r3 pv
  have enter (e : Arc (Site A)) (h : P (slot e.1)) : P (flipRow (old (g.send e).1)) := by
    have k := step (lift e) h
    rw [transmit] at k
    exact k
  have seed : ∃ v, P (slot v) := by
    rcases leg_cases x with ⟨v,rfl⟩|⟨r,rfl⟩
    · exact ⟨v,a⟩
    exact ⟨site r,through r a⟩
  obtain ⟨v,b⟩ := seed
  have go (u : Site A) : P (slot u) :=
    h (fun t => P (slot t)) (fun e m => advance _ (enter e m)) v u b
  rcases leg_cases y with ⟨u,rfl⟩|⟨r,rfl⟩
  · exact go u
  have finish := enter (g.recv (site r,false)) (go _)
  rw [g.right] at finish
  exact finish

theorem strong_all {ps : List (Pair (Bosboom.Node X C))} {o : Bosboom.Order X C}
    {g : Network B} {qs : List (Pair B)} {φ : Bosboom.Node X C → B}
    (a : Plan (Bosboom.base o) ps g qs φ) : Strong g := by
  induction a with
  | start => exact strong_base o
  | reorder _ _ ih => exact ih
  | tie _ _ ih => exact strong_tie ih _
  | cross _ ih => exact strong_cross ih

end Weave
#print axioms Weave.strong_all


