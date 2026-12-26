-- SPDX-License-Identifier: MIT
-- 先造全盘固定的小方块表。选定树后只改变随路线附加的单格。
import ArmBody
import SignalInput

namespace Upper.Forge
open TileCharge Lattice Pipe Units
open Grid (Kit Post)
open Corner (flip mirror)

abbrev Plan := Option (Bool × List Nat)

def remote (p : Plan) (i : Bool) : Bool := match p with
  | none => false
  | some (l,_) => decide (i ≠ l)

def involve (p : Plan) (u : Post) := match p with
  | none => u.z
  | some (_,vs) => choice vs u

inductive Rod (r : Kit) (j : Nat) where
  | empty (out : j ∉ r.rest)
  | ordinary (tag : r.post j = none) (a : Mosaic) (wire : List Hop)
      (built : Built (Field r j false) a) (wound : a.Wound wire)
  | marked (u : Post) (tag : r.post j = some u) (t : SwitchBody r j u)

structure Factory (r : Kit) where
  center : Trunk r
  head : ∀ i, Arm r i
  rod : ∀ j, Rod r j

variable {r : Kit} {n j : Nat} {u : Post} {x : Cell} {i : Bool}
variable {vs : List Nat} {m : Mark}

theorem rod_available (h : Spec r n) (j : Nat) : Nonempty (Rod r j) := by
  by_cases mem : j ∈ r.rest
  · cases tag : r.post j with
    | none =>
      obtain ⟨a,built⟩ := plain_tube h mem tag
      obtain ⟨s,wound⟩ := Mosaic.wind built.1
      exact ⟨.ordinary tag a s built wound⟩
    | some u =>
      obtain ⟨t⟩ := switch_body h tag
      exact ⟨.marked u tag t⟩
  exact ⟨.empty mem⟩

theorem factory_available (h : Spec r n) : Nonempty (Factory r) := by
  obtain ⟨core⟩ := trunk_body h
  exact ⟨⟨core,fun i => Classical.choice (arm_body h i),fun j => Classical.choice (rod_available h j)⟩⟩

namespace Rod

def sets : Rod r j → Plan → Net
  | .empty _,_ => []
  | .ordinary _ _ wire _ _,_ => net wire
  | .marked u _ t,p => t.materials (involve p u)

def transposed : Rod r j → Bool
  | .marked u _ _ => u.cut.axis
  | _ => false

variable (t : Rod r j)

theorem same (p : Plan) (m : Mark) :
    Unit.box m ∈ t.sets p ↔ Unit.box m ∈ t.sets none := by
  cases t with
  | marked _ _ t => exact t.same _ _ _
  | _ => rfl

theorem packed (h : Spec r n) (p : Plan) : Packed (t.sets p) := by
  cases t with
  | empty => trivial
  | ordinary _ _ _ built wound => exact wound.packed built.1
  | marked _ tag t => exact t.packed h tag _

theorem bridge (h : Spec r n) (post : r.post j = some u) :
    Unit.box (u.bridge r.size) ∈ t.sets none := by
  cases t with
  | empty out => exact False.elim (out (h.marks _ _ post).1)
  | ordinary tag => simp [post] at tag
  | marked v tag t =>
    have eq := Option.some.inj (post.symm.trans tag)
    subst v
    exact t.bridge _

theorem present (h : Spec r n) (mem : j ∈ r.rest) : ∃ m, Unit.box m ∈ t.sets none := by
  cases t with
  | empty out => contradiction
  | ordinary tag a wire built wound =>
    obtain ⟨e,edge⟩ := h.plain j mem
    have atStart : Field r j false (atLine r e (front r j false e)) :=
      ⟨e,⟨edge,by rw [tag];trivial⟩,(endpoints h _ _ _).1⟩
    apply space_has_box (x := atLine r e (front r j false e))
    exact (wound.cover _).mpr ((built.2.1 _).mpr ⟨_,atStart,by unfold Big; omega⟩)
  | marked _ _ t => exact ⟨_,t.bridge _⟩

theorem printed (h : Spec r n) (hit : Has (t.sets none) x) : On n x ∧ r.raw.Stamped j x := by
  cases t with
  | empty => obtain ⟨_,bad,_⟩ := hit;contradiction
  | ordinary tag a wire built wound =>
    have fd := (built.2.1 _).mp ((wound.cover _).mp hit)
    exact ⟨Field.fit h fd,field_stamp h fd⟩
  | marked _ tag t => exact t.printed h tag hit

theorem dots (hit : Unit.dot x ∈ t.sets (some (i,vs))) : Grid.Dot r i j x := by
  cases t with
  | empty => contradiction
  | ordinary => exact False.elim (net_no_dot hit)
  | marked _ tag t => exact Or.inr ⟨_,tag,t.dot hit⟩

end Rod

namespace Factory
variable (a : Factory r)

def bank (p : Plan) (j : Nat) : Net :=
  if j = r.P then net a.center.wire else
  if j = r.Q false then (a.head false).materials (remote p false) else
  if j = r.Q true then (a.head true).materials (remote p true) else
  if j ∈ r.rest then (a.rod j).sets p else []

def axis (j : Nat) :=
  if j = r.P then false else
  if j = r.Q false then false else
  if j = r.Q true then true else (a.rod j).transposed

def kit := {r with bank := a.bank none}

theorem main (p : Plan) : a.bank p r.P = net a.center.wire := by simp [bank]

theorem side (h : Spec r n) (p : Plan) (i : Bool) :
    a.bank p (r.Q i) = (a.head i).materials (remote p i) := by
  have small := h.branch_name i
  have neq := small.1.symm
  have diff := small.2
  cases i <;> simp only [Bool.not_true,Bool.not_false] at diff <;> simp [bank,neq,diff]

theorem other (h : Spec r n) (p : Plan) (mem : j ∈ r.rest) :
    a.bank p j = (a.rod j).sets p := by
  obtain ⟨a,b⟩ := h.old mem
  simp [bank,a,b,mem]

theorem off (p : Plan) (absent : j ∉ r.ids) : a.bank p j = [] := by
  simp [Kit.ids] at absent
  simp [bank,absent]

theorem main_axis : a.axis r.P = false := by simp [axis]

theorem side_axis (h : Spec r n) (i : Bool) : a.axis (r.Q i) = i := by
  have small := h.branch_name i
  have neq := small.1.symm
  have diff := small.2
  cases i <;> simp only [Bool.not_true,Bool.not_false] at diff <;> simp [axis,neq,diff]

theorem other_axis (h : Spec r n) (mem : j ∈ r.rest) : a.axis j = (a.rod j).transposed := by
  obtain ⟨a,b⟩ := h.old mem
  simp [axis,a,b]

theorem present (h : Spec r n) (j : Nat) (mem : j ∈ r.ids) : ∃ m, Unit.box m ∈ a.bank none j := by
  simp [Kit.ids] at mem
  rcases mem with rfl|rfl|rfl|mem
  · rw [a.main]
    exact a.center.inhabited
  · rw [a.side h]
    exact ⟨_,((a.head _).heads h _).1⟩
  · rw [a.side h]
    exact ⟨_,((a.head _).heads h _).1⟩
  rw [a.other h _ mem]
  exact (a.rod _).present h mem

theorem printed (h : Spec r n) (mem : j ∈ r.ids) (hit : Has (a.bank none j) x) :
    On n x ∧ r.raw.Stamped j x := by
  simp [Kit.ids] at mem
  rcases mem with rfl|rfl|rfl|mem
  · rw [a.main] at hit
    exact a.center.printed h hit
  · rw [a.side h] at hit
    exact (a.head _).printed h hit
  · rw [a.side h] at hit
    exact (a.head _).printed h hit
  rw [a.other h _ mem] at hit
  exact (a.rod _).printed h hit

theorem packed (h : Spec r n) (p : Plan) (j : Nat) (mem : j ∈ r.ids) :
    Packed (a.bank p j) := by
  simp [Kit.ids] at mem
  rcases mem with rfl|rfl|rfl|mem
  · rw [a.main]
    exact a.center.packed
  · rw [a.side h]
    exact (a.head _).packed h _
  · rw [a.side h]
    exact (a.head _).packed h _
  rw [a.other h _ mem]
  exact (a.rod _).packed h _

end Factory

namespace Factory
variable (a : Factory r)

theorem same (h : Spec r n) (p : Plan) (j : Nat) (mem : j ∈ r.ids) (m : Mark) :
    Unit.box m ∈ a.bank p j ↔ Unit.box m ∈ a.bank none j := by
  simp [Kit.ids] at mem
  rcases mem with rfl|rfl|rfl|mem
  · rw [a.main,a.main]
  · rw [a.side h,a.side h]
    exact Corner.branch_board _ _ _ _ _ _
  · rw [a.side h,a.side h]
    exact Corner.branch_board _ _ _ _ _ _
  rw [a.other h _ mem,a.other h _ mem]
  exact (a.rod _).same _ _

theorem arm_dot {l : Bool} (hit : Unit.dot x ∈ (a.head l).materials (remote (some (i,vs)) l)) :
    Grid.Dot r i (r.Q l) x := by
  obtain ⟨other,star⟩ := (a.head l).dots hit
  have eq : l = !i := by
    cases i <;> cases l <;> first | rfl | contradiction
  exact Or.inl ⟨congrArg r.Q eq,eq ▸ star⟩

theorem dots (h : Spec r n) (j : Nat) (mem : j ∈ r.ids) (x : Cell)
    (hit : Unit.dot x ∈ a.bank (some (i,vs)) j) : Grid.Dot r i j x := by
  simp [Kit.ids] at mem
  rcases mem with rfl|rfl|rfl|mem
  · rw [a.main] at hit
    exact False.elim (net_no_dot hit)
  · rw [a.side h] at hit
    exact a.arm_dot hit
  · rw [a.side h] at hit
    exact a.arm_dot hit
  rw [a.other h _ mem] at hit
  exact (a.rod _).dots hit

theorem heads (h : Spec r n) (i : Bool) :
    Unit.box (r.heads i).U ∈ a.bank none (r.Q i) ∧ Unit.box (r.heads i).N ∈ a.bank none (r.Q i) := by
  rw [a.side h]
  exact (a.head _).heads h _

theorem leaves (h : Spec r n) (i : Bool) (m : Mark) (mem : m ∈ Corner.leaves (r.tip i) i) :
    Unit.box m ∈ a.bank none (r.Q i) := by
  rw [a.side h]
  exact (a.head _).leaves _ mem

theorem bridge (h : Spec r n) (post : r.post j = some u) :
    Unit.box (u.bridge r.size) ∈ a.bank none j := by
  rw [a.other h _ (h.marks _ _ post).1]
  exact (a.rod _).bridge h post

end Factory

namespace Factory
variable (a : Factory r)

theorem spec (h : Spec r n) : Spec a.kit n := by
  refine ⟨?_,h.total,h.aligned,h.room,h.inside,h.allLegs,h.actual,h.elbowOnly,h.bent,
    h.joins,h.forks,h.plain,h.fibers,h.center,h.tails,h.marks⟩
  exact ⟨h.frame.drawing,h.frame.bias,h.frame.distinct,h.frame.room⟩

theorem ink_swap {d f : Physical.RootPlan} {g : Coarse.Drawing} {s : Grid.Scale}
    {p q : Cell} (wide : f.D = d.D) (level : f.depth = d.depth) (arm : f.tip = d.tip)
    (h : Grid.Ink g d s p q x) : Grid.Ink g f s p q x := by
  cases h with
  | line run =>
    apply Grid.Ink.line
    simp only [Grid.Lane,Grid.trim,wide,arm] at run ⊢
    exact run
  | joint path => exact .joint path
  | head cap =>
    apply Grid.Ink.head
    unfold Grid.CapCell
    rwa [arm]
  | @trunk k y scale occupied =>
    refine .trunk (n := k) ?_ ?_
    · rwa [level]
    · rwa [level]

theorem ink {p q : Cell} (h : Grid.Ink r.drawing r.plan r.size p q x) :
    Grid.Ink a.kit.drawing a.kit.plan a.kit.size p q x :=
  ink_swap (d := r.plan) (f := a.kit.plan) rfl rfl (by funext; rfl) h

theorem stamp (h : r.raw.Stamped j x) : a.kit.raw.Stamped j x := by
  obtain ⟨p,q,edge,ink,sides⟩ := h
  exact ⟨p,q,edge,a.ink ink,sides⟩

theorem ready (h : Spec r n) : a.kit.Ready n := by
  refine ⟨(a.spec h).frame,h.total,a.packed h none,a.present h,?_,?_,a.heads h,a.leaves h,?_⟩
  · intro j mem m live x onBlock
    exact (a.printed h mem ⟨_,live,onBlock⟩).1
  · intro j mem m live x onBlock
    exact a.stamp (a.printed h mem ⟨_,live,onBlock⟩).2
  intro j u post
  obtain ⟨mem,split,_⟩ := h.marks j u post
  exact ⟨mem,split,h.internal post,a.bridge h post⟩

#print axioms factory_available
#print axioms same
#print axioms dots
#print axioms ready
end Factory

-- MARKER
end Upper.Forge
