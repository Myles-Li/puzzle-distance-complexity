-- SPDX-License-Identifier: MIT
-- 所有管道可以按局部轴建造。实际落盘时同时反射微块和共边门。
import ConnectRun

namespace Upper.Forge
open TileCharge Lattice Corner
open Grid (Kit Post)
open Physical (coord along across)

def reflect (i : Bool) (s : Set) : Set := fun p => s (flip i p)

def flipSide (i : Bool) (d : Pipe.Side) :=
  if i then match d with
    | .east => Pipe.Side.south
    | .north => Pipe.Side.west
    | .west => Pipe.Side.north
    | .south => Pipe.Side.east
  else d

theorem flip_side (i : Bool) (d : Pipe.Side) : flipSide i (flipSide i d) = d := by
  cases i <;> cases d <;> rfl

theorem flip_step (i : Bool) (p : Cell) (d : Pipe.Side) :
    flip i (step p d) = step (flip i p) (flipSide i d) := by
  cases i <;> cases d <;> rfl

theorem flip_big (i : Bool) (p q : Cell) : Pipe.Big (flip i p) (flip i q) ↔ Pipe.Big p q := by
  cases i <;> simp [Pipe.Big,Corner.flip,coord] <;> omega

theorem flip_aligned (i : Bool) (p : Cell) : Aligned (flip i p) ↔ Aligned p := by
  cases i <;> simp [Aligned,Corner.flip,coord,and_comm]

theorem flip_on (i : Bool) (p : Cell) (n : Nat) : On n (flip i p) ↔ On n p := by
  cases i <;> simp [on_iff,Corner.flip,coord] <;> omega

theorem flip_coord (i : Bool) (x y : Int) : flip i (coord i x y) = (x,y) := by
  cases i <;> rfl

theorem flip_along (i : Bool) (p : Cell) :
    (flip i p).1 = along i p ∧ (flip i p).2 = across i p := by
  cases i <;> exact ⟨rfl,rfl⟩

theorem reflect_iff {i : Bool} {s : Set} {p : Cell} :
    reflect i s (flip i p) ↔ s p := by rw [reflect,flip_flip]

theorem reflect_foot {i : Bool} {s : Set} {p : Cell} :
    Foot (reflect i s) p ↔ Foot s (flip i p) := by
  constructor
  · rintro ⟨q,hq,h⟩
    exact ⟨flip i q,hq,(flip_big i q p).mpr h⟩
  · rintro ⟨q,hq,h⟩
    exact ⟨flip i q,reflect_iff.mpr hq,(flip_big i _ _).mp (by rwa [flip_flip])⟩

theorem reflect_flood {i : Bool} {s P : Set} (cl : Flood (reflect i s) P) :
    Flood s (reflect i P) := by
  intro p hp cur d target
  have h := cl _ (reflect_iff.mpr hp) cur (flipSide i d) (by
    rw [← flip_step]
    exact reflect_iff.mpr target)
  rwa [reflect,flip_step]

theorem reflect_connected {i : Bool} {s : Set} (cl : Lattice.Connected s) :
    Lattice.Connected (reflect i s) := by
  rintro P ⟨x,hx,px⟩ flood p hp
  have lit := cl (reflect i P) ⟨flip i x,hx,reflect_iff.mpr px⟩ (reflect_flood flood) _ hp
  exact reflect_iff.mp lit

variable {r : Kit} {n j : Nat} {b i : Bool}

theorem grid_reflected (i : Bool) (p : Cell) (hp : reflect i (Field r j b) p) : Aligned p :=
  (flip_aligned _ _).mp (Field.aligned hp)

theorem bounded_reflected (h : Spec r n) (i : Bool) (j : Nat) (b : Bool) :
    Bounded (reflect i (Field r j b)) := by
  refine ⟨cells n,?_⟩
  intro p hp
  have on := Field.fit (b := b) (j := j) (x := flip i p) h ⟨flip i p,hp,by unfold Pipe.Big; omega⟩
  exact cells_cover ((flip_on i _ _).mp on)

theorem plain_tube (h : Spec r n) (mem : j ∈ r.rest) (none : r.post j = none) :
    ∃ a, Built (Field r j false) a := by
  obtain ⟨e,wire⟩ := h.plain _ mem
  have start : Field r j false (atLine r e (front r j false e)) :=
    ⟨e,⟨wire,by rw [none]; trivial⟩,(endpoints h j false e).1⟩
  exact unseeded (fun _ hp => Field.aligned hp) (connect_plain h mem none)
    (Field.bounded h _ _) start

#print axioms plain_tube
#print axioms reflect_connected

end Upper.Forge
