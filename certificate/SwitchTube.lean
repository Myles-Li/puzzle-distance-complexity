-- SPDX-License-Identifier: MIT
-- 切线后两边分别拼圈。窗口里的薄端帽、标准端帽、两叶和桥都在正确的粗格边上。
import SwitchField
import GridZones

namespace Upper.Forge
open TileCharge Lattice Pipe Units
open Grid (Kit Post Lane Scale)
open Physical (coord along across)
open Corner (flip flip_flip mirror)
open Diagonal (Cut Halves)

variable {r : Kit} {n j : Nat} {b i : Bool} {u : Post} {x p : Cell}

/-- 每个带开关的管只制作一次，改变进入端只影响单格计数。 -/
structure SwitchBody (r : Kit) (j : Nat) (u : Post) where
  shell : Bool → Mosaic
  wire : Bool → List Hop
  built : ∀ b, Built (reflect u.cut.axis (Field r j b)) (shell b)
  wound : ∀ b, ((Cut.mk (u.anchor r.size) shell).halves.part b).Wound (wire b)

theorem hole_step (o : Cell) (b : Bool) :
    Diagonal.corridor o (step (Diagonal.seat o b) (Diagonal.face b)) := by
  cases b <;> simp [Diagonal.corridor,Diagonal.seat,Diagonal.face,Diagonal.atC,
    step,east,west] <;> omega

theorem clear_tube (h : Spec r n) (tag : r.post j = some u) {shell : Bool → Mosaic}
    (body : ∀ b, Built (reflect u.cut.axis (Field r j b)) (shell b)) :
    (Cut.mk (u.anchor r.size) shell).Clear := by
  have occ (b : Bool) (p : Cell) : (shell b).Occ p ↔ Foot (Field r j b) (flip u.cut.axis p) :=
    ((body b).2.1 p).trans reflect_foot
  have outside (b : Bool) (p : Cell) (mid : Foot (Field r j b) (flip u.cut.axis p)) :
      ¬ Diagonal.corridor (u.anchor r.size) p := by
    have out := cavity_empty h tag b _ mid
    rwa [flip_flip] at out
  refine ⟨?_,fun b p z => outside b p ((occ b _).mp z),?_⟩
  · intro b
    refine ⟨(body b).1,(body b).2.2 _ (cap_member h tag b) _ ?_⟩
    intro err
    exact outside b _ (reflect_foot.mp ⟨_,err,by unfold Big;omega⟩) (hole_step _ b)
  · intro x a c
    exact halves_disjoint h tag _ ((occ _ _).mp a) ((occ _ _).mp c)

theorem switch_body (h : Spec r n) (tag : r.post j = some u) :
    Nonempty (SwitchBody r j u) := by
  have make (b : Bool) : ∃ a, Built (reflect u.cut.axis (Field r j b)) a :=
    unseeded (grid_reflected _) (reflect_connected (half_connected h tag b))
      (bounded_reflected h _ _ _) (cap_member h tag b)
  obtain ⟨l,left⟩ := make false
  obtain ⟨v,right⟩ := make true
  let shell := fun b : Bool => if b then v else l
  have body (b : Bool) : Built (reflect u.cut.axis (Field r j b)) (shell b) := by
    cases b <;> assumption
  obtain ⟨wire,wind⟩ := Halves.wind (Cut.legal (clear_tube h tag body))
  exact ⟨⟨shell,wire,body,wind⟩⟩

theorem cavity_on (h : Spec r n) (tag : r.post j = some u)
    (loc : Diagonal.corridor (u.anchor r.size) (flip u.cut.axis x)) :
    On n x := by
  have low := (h.marks _ _ tag).2.2.2
  have step := r.size.step low
  rw [Scale.row_zero] at step
  obtain ⟨lo,hi,a,c⟩ := h.inside (Segment.selected u) j (h.marks _ _ tag).2.1.wire
  have lx := nonneg_row r.size lo
  have ly := nonneg_row r.size hi
  have inside := h.internal tag
  have wide := r.size.wide
  have thick := r.size.thick
  simp only [Segment.high,Segment.selected] at a c lx ly
  unfold Post.Internal at inside
  rw [on_iff]
  cases k : u.cut.axis <;> simp [k,Post.anchor,Diagonal.corridor,Corner.flip,coord,along,across,
    Grid.ahead,Coarse.southOf,Coarse.eastOf,Scale.row_next] at step a c loc <;> omega

theorem cavity_ready (h : Spec r n) (tag : r.post j = some u)
    (loc : Diagonal.corridor (u.anchor r.size) (flip u.cut.axis x)) (sec : u.Section r.size x) :
    On n x ∧ r.raw.Stamped j x := by
  refine ⟨cavity_on h tag loc,_,_,(h.marks _ _ tag).2.1.wire,.joint (cavity_splice h tag loc),?_⟩
  intro v post _ _
  change r.post j = some v at post
  rw [tag] at post
  exact (Option.some.inj post : u = v) ▸ sec

theorem flipped (i : Bool) (s : Net) (x : Cell) :
    Has (mirror i s) x ↔ Has s (flip i x) := by
  simpa using Corner.flip_in i s (flip i x)

theorem flipped_marks {s t : Net} (h : ∀ m, Unit.box m ∈ s ↔ Unit.box m ∈ t)
    (i : Bool) (m : Mark) : Unit.box m ∈ mirror i s ↔ Unit.box m ∈ mirror i t := by
  constructor
  · intro mem
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp mem
    cases x with
    | dot => contradiction
    | box a => exact List.mem_map.mpr ⟨_,(h a).mp hx,eq⟩
  · intro mem
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp mem
    cases x with
    | dot => contradiction
    | box a => exact List.mem_map.mpr ⟨_,(h a).mpr hx,eq⟩

theorem flipped_dot {i : Bool} {s : Net} (h : Unit.dot x ∈ mirror i s) :
    Unit.dot (flip i x) ∈ s := by
  obtain ⟨y,hy,eq⟩ := List.mem_map.mp h
  cases y
  · simp only [Corner.flipUnit,Unit.dot.injEq] at eq
    rwa [← eq,flip_flip]
  · contradiction

theorem mirror_in {i : Bool} {s : Net} {m : Mark} (h : Unit.box m ∈ s) :
    Unit.box (Corner.flipMark i m) ∈ mirror i s := List.mem_map.mpr ⟨_,h,rfl⟩

theorem net_no_dot {s : List Hop} : Unit.dot x ∉ net s := by
  intro h
  obtain ⟨_,_,eq⟩ := List.mem_map.mp h
  contradiction

theorem space_has_box {s : List Hop} (h : Has (net s) x) : ∃ m, Unit.box m ∈ net s := by
  obtain ⟨u,mem,_⟩ := h
  cases u with
  | dot => exact False.elim (net_no_dot mem)
  | box m => exact ⟨m,mem⟩

namespace SwitchBody

def body (t : SwitchBody r j u) : Cut := ⟨u.anchor r.size,t.shell⟩
def materials (t : SwitchBody r j u) (b : Bool) :=
  mirror u.cut.axis (t.body.halves.build t.wire b u.z)

variable (t : SwitchBody r j u)

theorem legal (h : Spec r n) (tag : r.post j = some u) :
    t.body.halves.Legal := Cut.legal (clear_tube h tag t.built)

theorem packed (h : Spec r n) (tag : r.post j = some u) (b : Bool) :
    Packed (t.materials b) := Corner.flip_packed _ (Halves.packed (t.legal h tag) t.wound _ _)

theorem cost (b : Bool) : total Unit.dots (t.materials b) = Diagonal.price b u.z := by
  rw [materials,(Corner.flip_counts _ _).2]
  exact (Halves.costs t.wound b u.z).2

theorem same (b c : Bool) (m : Mark) :
    Unit.box m ∈ t.materials b ↔ Unit.box m ∈ t.materials c :=
  flipped_marks (t.body.halves.boards t.wire b c u.z) _ m

theorem bridge (b : Bool) : Unit.box (u.bridge r.size) ∈ t.materials b :=
  mirror_in (mem_cat.mpr (Or.inr (mem_cat.mpr (Or.inl (by simp [body,Cut.halves])))))

theorem dot (hit : Unit.dot x ∈ t.materials b) : u.Gap r.size x := by
  have g := flipped_dot hit
  simp only [Halves.build,mem_cat,Diagonal.center] at g
  rcases g with (l|v) | (l|v)
  · exact False.elim (net_no_dot l)
  · exact False.elim (net_no_dot v)
  · simp at l
  unfold Diagonal.extra at v
  split at v
  · simp at v
  simp [body,Cut.halves] at v
  have a := congrArg Prod.fst v
  have c := congrArg Prod.snd v
  cases z : u.z <;>
    simp [z,Post.Gap,Post.point,(flip_along _ _).1,(flip_along _ _).2,Diagonal.gap,Diagonal.atC]
      at a c ⊢ <;> omega

end SwitchBody

theorem leaf_section (u : Post) (size : Scale) (x : Cell)
    (loc : Has (Diagonal.center (u.anchor size) u.z u.z) (flip u.cut.axis x)) :
    u.Section size x := by
  have mem {m : Mark} (h : (Unit.box m).Has (flip u.cut.axis x)) :
      x ∈ (Corner.flipMark u.cut.axis m).labels := by
    have g := (Corner.flip_labels u.cut.axis _ _).mpr h
    rw [flip_flip] at g
    exact g
  simp [Diagonal.center,Diagonal.extra,Units.Has] at loc
  unfold Post.Section
  rcases loc with loc | loc | loc
  · exact .inr (.inr (.inl (mem loc)))
  · exact .inr (.inr (.inr (.inl (mem loc))))
  · exact .inr (.inr (.inr (.inr (mem loc))))

namespace SwitchBody
variable (t : SwitchBody r j u)

theorem side (h : Spec r n) (tag : r.post j = some u)
    (loc : Has (net (t.wire b)) (flip u.cut.axis x)) :
    On n x ∧ r.raw.Stamped j x := by
  have atPart := ((t.wound b).cover _).mp loc
  change (t.shell b).Occ (flip u.cut.axis x) ∨
    (Diagonal.extension (u.anchor r.size) b).Occ (flip u.cut.axis x) at atPart
  rcases atPart with body | extra
  · have fd := reflect_foot.mp (((t.built b).2.1 _).mp body)
    rw [flip_flip] at fd
    exact ⟨Field.fit h fd,field_stamp h fd⟩
  obtain ⟨zone,_,wall⟩ := Diagonal.zone extra
  apply cavity_ready h tag zone
  cases b <;> simp [Post.Section,Post.point,(flip_along _ _).1] at wall ⊢ <;> omega

theorem printed (h : Spec r n) (tag : r.post j = some u)
    (loc : Has (t.materials u.z) x) : On n x ∧ r.raw.Stamped j x := by
  have hit := (flipped _ _ _).mp loc
  rw [Halves.build,has_cat,has_cat] at hit
  rcases hit with (l|v)|g
  · exact t.side h tag l
  · exact t.side h tag v
  have area := (Diagonal.window g).1
  change Diagonal.Window (u.anchor r.size) (flip u.cut.axis x) at area
  exact cavity_ready h tag (by unfold Diagonal.corridor; unfold Diagonal.Window at area; omega)
    (leaf_section u r.size x g)

theorem occupied (b c : Bool) (loc : Foot (Field r j b) x) : Has (t.materials c) x := by
  apply (flipped _ _ _).mpr
  rw [Halves.build,has_cat,has_cat]
  have old : (t.shell b).Occ (flip u.cut.axis x) :=
    ((t.built b).2.1 _).mpr (reflect_foot.mpr (by rwa [flip_flip]))
  have lit := ((t.wound b).cover _).mpr (Or.inl old)
  cases b
  · exact .inl (.inl lit)
  · exact .inl (.inr lit)

#print axioms printed
#print axioms occupied
#print axioms dot
#print axioms bridge
#print axioms switch_body
end SwitchBody

-- MARKER
end Upper.Forge
