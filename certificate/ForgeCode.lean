-- SPDX-License-Identifier: MIT
-- 可执行的实格制板器。证明参数只说明粗图和有限输入表一致，执行时会被擦除。
import GridCode

namespace Upper.Forge.Survey
open TileCharge Lattice Pipe
open Grid (Kit Post)
open Physical (coord)
open Corner (flip)
open Stair (exitPos mainSide)

variable {s : Survey} {r : Kit} {n j : Nat} {i b : Bool} {u : Post}

def count (r : Kit) := ((r.size.L-r.plan.depth-16)/4).toNat

theorem width (h : Spec r n) : r.size.L = Stair.width r.plan.depth (count r) := by
  obtain ⟨m,scale⟩ := h.stairs
  have eq : count r = m := by
    unfold count
    rw [scale,Stair.width]
    have e : ((r.plan.depth:Int)+4*m+16-r.plan.depth-16)/4 = m := by omega
    rw [e,Int.toNat_ofNat]
  rwa [eq]

def midSockets (r : Kit) (p : Cell) (d : Side) :=
  let a := r.plan.depth
  let m := count r
  decide ((p = exitPos a m false ∧ d = mainSide false) ∨
          (p = exitPos a m true ∧ d = mainSide true))

def sideSocket (r : Kit) (p : Cell) (d : Side) := decide (p = (12*r.size.R+16,0) ∧ d = .east)

theorem mid_equiv (r : Kit) (p : Cell) (d : Side) :
    midSockets r p d = true ↔ mainDoors r (count r) p d := by
  simp only [midSockets,decide_eq_true_eq,mainDoors]
  constructor
  · rintro (h|h)
    · exact ⟨false,h⟩
    exact ⟨true,h⟩
  rintro ⟨b,h⟩
  cases b
  · exact .inl h
  exact .inr h

theorem side_equiv (r : Kit) (p : Cell) (d : Side) :
    sideSocket r p d = true ↔ armDoors r p d := by simp [sideSocket,armDoors]

def primary (s : Survey) (r : Kit) :=
  (s.data r r.P false false (midSockets r)).grow (Stair.bend r.plan.depth (count r))

def stem (s : Survey) (r : Kit) (i : Bool) :=
  (s.data r (r.Q i) false i (sideSocket r)).grow (Bend.adjusted r i).mesh

theorem primary_ok (ok : s.Ok r) (h : Spec r n) :
    Build (Stair.bend r.plan.depth (count r)) (mainDoors r (count r))
      (Field r r.P false) (Field r r.P false) (s.primary r) := by
  have fd := ok.covers (i := false) (b := false) (j := r.P) h (by simp [Kit.ids]) (mid_equiv r)
  exact fd.grows (main_source h (width h)) (fun _ hit => Field.aligned hit) (main_growth h (width h))

theorem stem_ok (ok : s.Ok r) (h : Spec r n) (i : Bool) :
    Build (Bend.adjusted r i).mesh (armDoors r) (reflect i (Field r (r.Q i) false))
      (reflect i (Field r (r.Q i) false)) (s.stem r i) := by
  have fd := ok.covers (i := i) (b := false) h (r.q_mem i) (side_equiv r)
  exact fd.grows (arm_source h i) (grid_reflected _) (arm_growth h i)

def buildMain (ok : s.Ok r) (h : Spec r n) : Trunk r :=
  ⟨count r,s.primary r,(s.primary r).windList,width h,primary_ok ok h,
    Mosaic.windList_ok (primary_ok ok h).legal⟩

def buildHead (ok : s.Ok r) (h : Spec r n) (i : Bool) : Arm r i :=
  ⟨s.stem r i,(s.stem r i).windList,stem_ok ok h i,Mosaic.windList_ok (stem_ok ok h i).legal⟩

def firstSite (sites : List Cell) : Cell :=
  match sites with
  | [] => (0,0)
  | p::_ => p

theorem first_ok {sites : List Cell} {p : Cell} (hit : p ∈ sites) :
    firstSite sites ∈ sites := by
  cases sites with
  | nil => contradiction
  | cons => simp [firstSite]

def solid (s : Survey) (r : Kit) (j : Nat) (b i : Bool) (p : Cell) :=
  (s.data r j b i (fun _ _ => false)).plain p

theorem solid_ok (ok : s.Ok r) (h : Spec r n) (mem : j ∈ r.rest)
    (linked : Lattice.Connected (Field r j b)) {p : Cell}
    (start : reflect i (Field r j b) p) : Built (reflect i (Field r j b)) (s.solid r j b i p) := by
  have id : j ∈ r.ids := by simp [Kit.ids,mem]
  apply Data.plain_ok _ _ (grid_reflected _) (reflect_connected linked) start
  · intro q
    simp [Survey.data,ok.sites_iff h id]
  intro q hq
  exact (ok.sites_iff h id).mpr hq

def plain (s : Survey) (r : Kit) (j : Nat) :=
  s.solid r j false false (firstSite (s.sites r j false false))

theorem plain_ok (ok : s.Ok r) (h : Spec r n) (mem : j ∈ r.rest)
    (absent : r.post j = none) : Built (Field r j false) (s.plain r j) := by
  have id : j ∈ r.ids := by simp [Kit.ids,mem]
  obtain ⟨e,wire⟩ := h.plain j mem
  have first : Field r j false (atLine r e (front r j false e)) :=
    ⟨e,⟨wire,by rw [absent];trivial⟩,(endpoints h _ _ _).1⟩
  have enroll : atLine r e (front r j false e) ∈ s.sites r j false false :=
    (ok.sites_iff h id).mpr first
  exact solid_ok (i := false) (b := false) ok h mem (connect_plain h mem absent)
    ((ok.sites_iff h id).mp (first_ok enroll))

def twin (s : Survey) (r : Kit) (j : Nat) (u : Post) (b : Bool) :=
  s.solid r j b u.cut.axis (Diagonal.seat (u.anchor r.size) b)

theorem twin_ok (ok : s.Ok r) (h : Spec r n) (tag : r.post j = some u) (b : Bool) :
    Built (reflect u.cut.axis (Field r j b)) (s.twin r j u b) :=
  solid_ok ok h (h.marks _ _ tag).1 (half_connected h tag b) (cap_member h tag b)

def buildSwitch (ok : s.Ok r) (h : Spec r n) (tag : r.post j = some u) : SwitchBody r j u :=
  let a := Diagonal.Cut.mk (u.anchor r.size) (s.twin r j u)
  let valid := Diagonal.Cut.legal (clear_tube h tag (twin_ok ok h tag))
  ⟨s.twin r j u,fun b => (a.halves.part b).windList,twin_ok ok h tag,
    fun b => Mosaic.windList_ok (valid.1 b)⟩

def buildRod (ok : s.Ok r) (h : Spec r n) (j : Nat) : Rod r j :=
  if mem : j ∈ r.rest then
    match tag : r.post j with
    | none => .ordinary tag (s.plain r j) (s.plain r j).windList (plain_ok ok h mem tag)
        (Mosaic.windList_ok (plain_ok ok h mem tag).1)
    | some u => .marked u tag (buildSwitch ok h tag)
  else .empty mem

def produce (ok : s.Ok r) (h : Spec r n) : Factory r :=
  ⟨buildMain ok h,buildHead ok h,buildRod ok h⟩

#print axioms produce
#print axioms primary_ok
#print axioms stem_ok
#print axioms solid_ok
#print axioms twin_ok

-- MARKER
end Upper.Forge.Survey
