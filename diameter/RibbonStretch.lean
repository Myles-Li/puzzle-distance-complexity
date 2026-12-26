-- SPDX-License-Identifier: MIT
-- 同一匹配对新分成两段。0、2 列向下走，1、3 列向上走。
import RibbonFan
namespace Weave
open ArcNet Wire Site Marked Fork Fork.Row
variable {X C A : Type} {s : Places X C (Site A)}
  {f : Network (Site A)} {d : Spec X C}
  {l r : List (Item (Site A) C)} {x : Item (Site A) C}

def stretched (i : Nat) (s : Places X C (Site A)) : Places X C (Site (Site A)) where
  src
    | old (old u) => s.src (old u)
    | old top => s.src top
    | old high => .pivot i 2
    | old low => s.src low
    | old bot => .pivot i 0
    | top => .pivot i 3
    | high => s.src high
    | low => .pivot i 1
    | bot => s.src bot
  dst
    | old (old u) => s.dst (old u)
    | old top => .pivot i 3
    | old high => s.dst high
    | old low => .pivot i 1
    | old bot => s.dst bot
    | top => s.dst top
    | high => .pivot i 2
    | low => s.dst low
    | bot => .pivot i 0

theorem leg_cases (v : Site (Site A)) :
    (∃ w, v = slot w) ∨ ∃ a, v = Ribbon.upstream a := by
  cases v with
  | old u =>
    cases u with
    | old w => exact Or.inl ⟨old w,rfl⟩
    | top => exact Or.inl ⟨top,rfl⟩
    | high => exact Or.inr ⟨r1,rfl⟩
    | low => exact Or.inl ⟨low,rfl⟩
    | bot => exact Or.inr ⟨r3,rfl⟩
  | top => exact Or.inr ⟨r0,rfl⟩
  | high => exact Or.inl ⟨high,rfl⟩
  | low => exact Or.inr ⟨r2,rfl⟩
  | bot => exact Or.inl ⟨bot,rfl⟩

theorem leg_src (i : Nat) (s : Places X C (Site A)) (v : Site A) :
    (stretched i s).src (slot v) = s.src v := by cases v <;> rfl

theorem leg_dst (i : Nat) (s : Places X C (Site A)) (v : Site A) :
    (stretched i s).dst (flipRow (old v)) = s.dst v := by cases v <;> rfl

theorem arm_src (i : Nat) (s : Places X C (Site A)) (a : Row) :
    (stretched i s).src (Ribbon.upstream a) = .pivot i (lane a) := by cases a <;> rfl

theorem arm_dst (i : Nat) (s : Places X C (Site A)) (a : Row) :
    (stretched i s).dst (Ribbon.downstream a) = .pivot i (lane a) := by cases a <;> rfl

theorem rem_stretch (i : Nat) {φ : Bosboom.Node X C → Site A}
    (h : Remembers s φ) : Remembers (stretched i s) (fun v => slot (φ v)) := by
  intro u v
  rcases leg_cases u with ⟨w,rfl⟩|⟨a,rfl⟩
  · rw [leg_src,h]
    exact ⟨congrArg _,fun e => slot_inj e⟩
  rw [arm_src]
  constructor
  · intro e; cases e
  intro e
  exact False.elim (arm_apart a false (φ v,false) (Prod.ext e rfl))

theorem transmit (f : Network (Site A)) (e : Arc (Site A)) :
    (column f).send (lift e) = mapArc (fun v => flipRow (old v)) (f.send e) := by
  change (column f).send (alternate.edge (image e)) = _
  simp only [column,Iso.relabel,Iso.leftEdge]
  change alternate.edge (Fork.send f (Fork.image e)) = _
  rw [Fork.main_send]
  rfl

variable [DecidableEq A]

theorem carry (i : Nat) (h : Slots d f s (l ++ x::r)) (e : Arc (Site A)) :
    Trail d (mapArc (stretched i s).src (lift e)) (queue (lift e) (spread i l x r))
      (mapArc (stretched i s).dst ((column f).send (lift e))) := by
  rw [transmit,spread,queue_join,queue_join,queue_move,queue_move,lift_queue]
  simp only [lift,mapArc,leg_dst,leg_src]
  have t := h e
  rw [queue_join,queue] at t
  exact t

theorem branched (i : Nat) (a : Row) (b : Bool) (l r : List (Item (Site A) C))
    (x : Item (Site A) C) (s : Places X C (Site A)) (f : Network (Site A))
    (d : Spec X C) :
    Trail d (mapArc (stretched i s).src (arm a b)) (queue (arm a b) (spread i l x r))
      (mapArc (stretched i s).dst ((column f).send (arm a b))) := by
  rw [spread,queue_join,queue_join,queue_off _ _ _ (arm_apart _ _),
    queue_off _ _ _ (arm_apart _ _),arm_queue,List.nil_append,List.append_nil]
  simp only [arm,Ribbon.double,mapArc,arm_src,arm_dst,Trail]
  cases b <;> exact ⟨rfl,rfl⟩

theorem stretch_slots (i : Nat) (h : Slots d f s (l ++ x::r)) :
    Slots d (column f) (stretched i s) (spread i l x r) := by
  rintro ⟨v,b⟩
  rcases leg_cases v with ⟨u,rfl⟩|⟨a,rfl⟩
  · exact carry i h (u,b)
  exact branched i a b _ _ _ _ _ _
end Weave
#print axioms Weave.stretch_slots

