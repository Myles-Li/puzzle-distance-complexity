-- SPDX-License-Identifier: MIT
-- 面外一点空闲时，拼圈仍保留对应的共边。对角开关还要排除已消耗的端帽接缝。
import Mouth

namespace Upper.Forge
open TileCharge Lattice Pipe Units
open Grid (Kit Post Scale)
open Corner (flip mirror flip_flip)
open Diagonal (Cut Halves)

variable {r : Kit} {n j : Nat} {p x : Cell} {u : Post} {i b : Bool}
variable {d : Side} {vs : List Nat}

theorem off_grid {s : Set} (out : ¬ Foot s (portNeighbor p d)) : ¬ s (step p d) :=
  fun hit => out ⟨_,hit,(Side.faces (touches p d)).1⟩

theorem edge_exposed {s : Set} {a : Mosaic} (ok : Built s a) (atP : s p)
    (out : ¬ a.Occ (portNeighbor p d)) : a.Free p d :=
  ok.2.2 _ atP _ (off_grid (fun hit => out ((ok.2.1 _).mpr hit)))

theorem seed_exposed {s : Set} {a seed : Mosaic} {sites : Cell → Side → Prop}
    (ok : Build seed sites s s a) (atP : s p)
    (out : ¬ a.Occ (portNeighbor p d)) : a.Free p d := by
  have free := mt (ok.points _).mpr out
  exact ok.faces _ atP _ (off_grid (fun hit => free (.inr hit))) (.inr (fun hit => free (.inl hit)))

theorem paid (o : Cell) (b : Bool) :
    (Diagonal.extension o b).Occ (portNeighbor (Diagonal.seat o b) (Diagonal.face b)) := by
  cases b <;> simp [Diagonal.extension,Mosaic.Occ,Diagonal.insertAt,portNeighbor,Diagonal.seat,
    Diagonal.face,Diagonal.atC,Shape.occupies,Shape.h,Shape.w] <;> omega

theorem cap_exposed {a : Cut} {s : Set} (ok : Built s (a.tube b)) (atP : s p)
    (out : ¬ (a.halves.part b).Occ (portNeighbor p d)) : (a.halves.part b).Free p d := by
  apply Cut.keep_other_end (edge_exposed ok atP (fun g => out (Or.inl g)))
  by_cases same : p = Diagonal.seat a.o b
  · right
    intro eq
    subst p d
    exact out (Or.inr (paid _ _))
  exact Or.inl same

def Serves (s : Net) (p : Cell) (i : Bool) (d : Side) (required : Prop) :=
  (∀ x, Big p x → Has s x) ∧ (required → Outlet s (entrance i p d))

theorem switch_open (t : SwitchBody r j u) (h : Spec r n) (tag : r.post j = some u)
    (loc : Field r j b p) (openCell : ¬ Has (t.materials u.z) (opening u.cut.axis p d)) :
    Outlet (t.materials b) (entrance u.cut.axis p d) := by
  let q := flip u.cut.axis p
  let f := flipSide u.cut.axis d
  have free : ¬ (t.body.halves.part b).Occ (portNeighbor q f) := by
    intro hit
    apply openCell
    apply (Corner.flip_in _ _ _).mpr
    rw [Halves.build,has_cat,has_cat]
    have live := ((t.wound b).cover _).mpr hit
    cases b
    · exact .inl (.inl live)
    exact .inl (.inr live)
  have exposure := cap_exposed (a := t.body) (b := b) (t.built b) (reflect_iff.mpr loc) free
  exact .rotated _ (.switch (t.legal h tag) t.wound exposure)

theorem Rod.serves (t : Rod r j) (h : Spec r n) (normal : j ∈ r.rest)
    (loc : Field r j (armChoice r j vs) p)
    (clear : ¬ Has (t.sets none) (opening t.transposed p d)) :
    Serves (t.sets (some (i,vs))) p t.transposed d (j ∈ r.plan.remaining i) := by
  cases t with
  | empty => contradiction
  | ordinary tag a wire built wound =>
    rw [armChoice,tag] at loc
    have outside : ¬ a.Occ (portNeighbor p d) :=
      fun hit => clear ((wound.cover _).mpr hit)
    exact ⟨fun x big => (wound.cover _).mpr ((built.2.1 _).mpr ⟨_,loc,big⟩),
      fun _ => Outlet.plain wound (edge_exposed built loc outside)⟩
  | marked u tag t =>
    rw [armChoice,tag] at loc
    exact ⟨fun x big => t.occupied (choice vs u) _ ⟨_,loc,big⟩,
      fun _ => switch_open t h tag loc clear⟩

theorem Trunk.serves (t : Trunk r) (h : Spec r n)
    (loc : Field r r.P (armChoice r r.P vs) p) :
    Serves (net t.wire) p false d (r.P ∈ r.plan.remaining i) := by
  rw [armChoice,inactive_main h] at loc
  refine ⟨fun _ big => t.occupied ⟨_,loc,big⟩,?_⟩
  intro current
  rcases List.mem_cons.mp current with here | mem
  · exact False.elim ((h.branch_name _).1 here)
  exact False.elim ((h.old mem).1 rfl)

theorem Arm.serves {l : Bool} (t : Arm r l) (h : Spec r n)
    (loc : Field r (r.Q l) (armChoice r (r.Q l) vs) p)
    (clear : ¬ Has (t.materials false) (opening l p d)) :
    Serves (t.materials (remote (some (i,vs)) l)) p l d (r.Q l ∈ r.plan.remaining i) := by
  rw [armChoice,inactive_head h] at loc
  refine ⟨fun _ big => t.occupied _ ⟨_,loc,big⟩,?_⟩
  intro current
  have ne : l ≠ i := by
    intro eq
    subst l
    rcases List.mem_cons.mp current with here | mem
    · exact (h.branch_name _).2 here
    exact (h.old mem).2 _ rfl
  have outside : ¬ t.shell.Occ (portNeighbor (flip l p) (flipSide l d)) := by
    intro hit
    apply clear
    apply has_cat.mpr
    exact .inl ((Corner.flip_in _ _ _).mpr ((t.wound.cover _).mpr hit))
  have free := seed_exposed t.built (reflect_iff.mpr loc) outside
  rw [show remote (some (i,vs)) l = true by simp [remote,ne]]
  exact .tail t.wound (t.foot h) free

namespace Factory

variable (a : Factory r)

theorem serves (h : Spec r n) (mem : j ∈ r.ids)
    (loc : Field r j (armChoice r j vs) p)
    (clear : ¬ Has (a.bank none j) (opening (a.axis j) p d)) :
    Serves (a.bank (some (i,vs)) j) p (a.axis j) d (j ∈ r.plan.remaining i) := by
  simp [Kit.ids] at mem
  rcases mem with rfl|rfl|rfl|mem
  · rw [a.main,a.main_axis]
    exact a.center.serves h loc
  · rw [a.side h,a.side_axis h] at clear ⊢
    exact (a.head _).serves h loc clear
  · rw [a.side h,a.side_axis h] at clear ⊢
    exact (a.head _).serves h loc clear
  rw [a.other h _ mem,a.other_axis h mem] at clear ⊢
  exact (a.rod _).serves h mem loc clear

#print axioms switch_open
#print axioms serves
end Factory

-- MARKER
end Upper.Forge
