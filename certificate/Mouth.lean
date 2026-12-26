-- SPDX-License-Identifier: MIT
-- 四臂口各自的大格原点、相邻带、朝向与门号。转置只有两个中格的号互换。
import PostFees

namespace Upper.Forge
open TileCharge Pipe Lattice Units
open Grid (Kit Post Scale)
open Coarse (Fork)
open Physical (coord along across)
open Corner (flip flip_flip)

def adjacent (f : Fork) : Side → Cell
  | .north => Coarse.northOf f.pos
  | .west => Coarse.westOf f.pos
  | .east => Coarse.eastOf f.pos
  | .south => Coarse.southOf f.pos

def outgoing (f : Fork) : Side → Segment
  | .north => ⟨Coarse.northOf f.pos,true⟩
  | .west => ⟨Coarse.westOf f.pos,false⟩
  | .east => ⟨f.pos,false⟩
  | .south => ⟨f.pos,true⟩

def mouth (s : Scale) (D : Nat) (f : Fork) : Side → Cell
  | .north => (s.row f.pos.1,s.row f.pos.2-4*(D:Int))
  | .west => (s.row f.pos.1-4*(D:Int),s.row f.pos.2)
  | .east => (s.row f.pos.1+4*(D:Int),s.row f.pos.2)
  | .south => (s.row f.pos.1,s.row f.pos.2+4*(D:Int))

def centerSlot : Side → Int
  | .north | .east => 2
  | .south | .west => 1

def centerIndex (i : Bool) (d : Side) := centerSlot (flipSide i d.opp)
def entrance (i : Bool) (p : Cell) (d : Side) :=
  flip i (Side.cap (flip i p) (flipSide i d))
def opening (i : Bool) (p : Cell) (d : Side) :=
  flip i (portNeighbor (flip i p) (flipSide i d))

theorem center_valid (i : Bool) (d : Side) :
    0 ≤ centerIndex i d ∧ centerIndex i d ≤ 3 := by
  cases i <;> cases d <;> decide

theorem center_at (s : Scale) (D : Nat) (f : Fork) (d : Side) (i : Bool) :
    slot (Grid.port s f) D (centerIndex i d) d = entrance i (mouth s D f d) d.opp := by
  cases d <;> cases i <;>
    simp [Grid.port,Grid.table,Scale.spot,slot,centerIndex,centerSlot,entrance,mouth,
      Corner.flip,coord,flipSide,Side.opp,Side.cap] <;> omega

theorem across_four (s : Scale) (D : Nat) (f : Fork) (d : Side) (k : Int)
    (lo : 0 ≤ k) (hi : k ≤ 3) :
    Big (mouth s D f d) (slot (Grid.port s f) D k d) := by
  cases d <;> simp [Grid.port,Grid.table,Scale.spot,slot,mouth,Big] <;> omega

theorem mouth_open (s : Scale) (D : Nat) (pos : 0 < D) (f : Fork) (d : Side) (i : Bool) :
    Grid.CrossZone s D f.pos (opening i (mouth s D f d) d.opp) := by
  cases i <;> cases d <;> simp [Grid.CrossZone,opening,Corner.flip,coord,mouth,Side.opp,
    flipSide,portNeighbor] <;> omega

theorem mouth_pin (s : Scale) (f : Fork) (d : Side) :
    f.pin (adjacent f d) (num (Grid.port s f) d) := by
  cases d <;> simp [Fork.pin,adjacent,num,Grid.port,Grid.table]

theorem outward (f : Fork) (d : Side) :
    ((outgoing f d).low = f.pos ∧ (outgoing f d).high = adjacent f d) ∨
    ((outgoing f d).high = f.pos ∧ (outgoing f d).low = adjacent f d) := by
  cases d
  · right; simp [outgoing,adjacent,Segment.high,Grid.ahead,Coarse.northOf,Coarse.southOf]
  · exact .inl ⟨rfl,rfl⟩
  · exact .inl ⟨rfl,rfl⟩
  right; simp [outgoing,adjacent,Segment.high,Grid.ahead,Coarse.westOf,Coarse.eastOf]

theorem mouth_axes (r : Kit) (f : Fork) (d : Side) :
    let e := outgoing f d
    let p := mouth r.size r.plan.D f d
    (e.low = f.pos ∧ p = atLine r e (r.size.row (along e.axis f.pos)+4*(r.plan.D:Int))) ∨
    (e.high = f.pos ∧ p = atLine r e (r.size.row (along e.axis f.pos)-4*(r.plan.D:Int))) := by
  cases d
  · right
    exact ⟨by simp [outgoing,Segment.high,Grid.ahead,Coarse.northOf,Coarse.southOf],rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩
  right
  exact ⟨by simp [outgoing,Segment.high,Grid.ahead,Coarse.westOf,Coarse.eastOf],rfl⟩

variable {r : Kit} {n j v : Nat} {f : Fork} {i b : Bool} {d : Side} {e : Segment}

theorem unselect_low (h : Spec r n) (paint : Paint r j b e.low) :
    (selected (r.post j) e && b) = false := by
  cases tag : r.post j with
  | none => rfl
  | some u =>
    by_cases eq : e = Segment.selected u
    · subst e
      have low := (h.marks _ _ tag).2.1.left
      have here : false = b := low.symm.trans (paint _ tag)
      rw [← here]
      simp
    simp [selected,eq]

theorem unselect_high (h : Spec r n) (paint : Paint r j b e.high) :
    (selected (r.post j) e && !b) = false := by
  cases tag : r.post j with
  | none => rfl
  | some u =>
    by_cases eq : e = Segment.selected u
    · subst e
      have high := (h.marks _ _ tag).2.1.right
      have here : true = b := high.symm.trans (paint _ tag)
      rw [← here]
      simp
    simp [selected,eq]

theorem mouth_run (h : Spec r n) (real : r.drawing.real v) (fEq : f = r.drawing.fork v)
    (leg : f.pin (adjacent f d) j) (paint : Paint r j b f.pos) :
    Field r j b (mouth r.size r.plan.D f d) := by
  subst f
  let f := r.drawing.fork v
  have pin : r.drawing.At f.pos (adjacent f d) j := h.actual _ real _ _ leg
  let e := outgoing f d
  have wire : e.Used r j := by
    change r.drawing.At (outgoing f d).low (outgoing f d).high j
    rcases outward f d with ⟨lo,hi⟩|⟨hi,lo⟩
    · rwa [lo,hi]
    rw [lo,hi]
    exact Or.symm pin
  have marked := Grid.trim_yes r.plan (show Grid.JunctionAt r.drawing f.pos from ⟨v,real,rfl⟩)
  rcases mouth_axes r f d with ⟨lo,eq⟩ | ⟨hi,eq⟩
  · refine ⟨e,ends_same h wire (.inl lo.symm) paint,?_⟩
    have off := h.drawing.off v real
    have bias := unselect_low h (e := e) (j := j) (b := b) (by rw [show e.low = f.pos from lo];exact paint)
    have fixed : front r j b e = r.size.row (along e.axis f.pos)+4*(r.plan.D:Int) := by
      simp only [front,bias,baseX,show e.low = f.pos from lo,if_neg off.1,if_neg off.2,
        marked,Bool.false_eq_true,if_false]
    rw [eq,← fixed]
    exact (endpoints h _ _ _).1
  · refine ⟨e,ends_same h wire (.inr hi.symm) paint,?_⟩
    have bias := unselect_high h (e := e) (j := j) (b := b) (by rw [show e.high = f.pos from hi]; exact paint)
    have fixed : rear r j b e = r.size.row (along e.axis f.pos)-4*(r.plan.D:Int) := by
      have advance : r.size.row (along e.axis f.pos) = baseX r e+r.size.L := by
        rw [← show e.high = f.pos from hi,e.step_along.1,Scale.row_next];rfl
      simp only [rear,bias,show e.high = f.pos from hi,marked,Bool.false_eq_true,if_false]
      omega
    rw [eq,← fixed]
    exact (endpoints h _ _ _).2

def armChoice (r : Kit) (j : Nat) (vs : List Nat) :=
  match r.post j with
  | none => false
  | some u => choice vs u

theorem arm_selected {vs : List Nat} (h : Spec r n) (ok : Alternating r)
    (tree : Junction.Tree r.g (r.plan.remaining i) vs) (mem : v ∈ vs)
    (leg : (r.drawing.fork v).pin (adjacent (r.drawing.fork v) d) j) :
    Paint r j (armChoice r j vs) (r.drawing.fork v).pos := by
  intro u tag
  have active := Grid.real_selected h tree v mem
  have cut := (h.marks _ _ tag).2.1
  have which := cut.endId v active _ (h.actual _ active _ _ leg)
  have color := ok.from_end tag tree (which ▸ mem)
  rw [armChoice,tag]
  exact color.symm

#print axioms mouth_run
#print axioms arm_selected
#print axioms center_at

-- MARKER
end Upper.Forge
