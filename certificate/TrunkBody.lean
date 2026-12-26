-- SPDX-License-Identifier: MIT
-- 角落主干：斜阶梯先连为一个种子。普通格树从它的东南两门继续生长。
import SwitchTube

namespace Upper.Forge
open TileCharge Lattice Pipe Units Coarse
open Grid (Kit Post Lane Scale)
open Physical (coord along across)
open Stair (bend width mainSide exitPos)

variable {r : Kit} {n j m : Nat} {b i : Bool} {x p : Cell} {e : Segment}

theorem axle (i : Bool) (p : Cell) (h : 0 ≤ p.1 ∧ 0 ≤ p.2) :
    0 ≤ along i p ∧ 0 ≤ across i p := by
  cases i <;> simp [along,across] <;> omega

theorem track_bounds (h : Spec r n) (path : Run r j b e p) (big : Big p x) :
    r.size.row (along e.axis e.low) ≤ along e.axis x ∧
    r.size.row (across e.axis e.low) ≤ across e.axis x ∧
    across e.axis x ≤ r.size.row (across e.axis e.low)+3 := by
  obtain ⟨a,_,q,k,_⟩ := path.lane h big
  have := Grid.trim_ge r.drawing r.plan e.low
  exact ⟨by omega,q,k⟩

theorem track_axes (h : Spec r n) (wire : e.Used r j) (path : Run r j b e p) (big : Big p x)
    (lo : 4 ≤ across e.axis x) (hi : across e.axis x ≤ r.size.L+7)
    (endpt : along e.axis x ≤ r.size.L+7) :
    e.low = elbow := by
  obtain ⟨a,q,k⟩ := track_bounds h path big
  have wide := r.size.wide
  have thick := r.size.thick
  obtain ⟨lx,ly,_⟩ := h.inside _ _ wire
  have nonneg := axle e.axis _ ⟨lx,ly⟩
  have y : across e.axis e.low = 1 := by
    apply r.size.snap
    · rw [Scale.row_one]; omega
    rw [Scale.row_one]; omega
  have v : along e.axis e.low ≤ 1 := by
    by_cases gt : 1 < along e.axis e.low
    · have two := r.size.step gt
      rw [Scale.row_one] at two
      omega
    omega
  have x1 : along e.axis e.low = 1 := by
    by_cases zero : along e.axis e.low = 0
    · have atEnd : e.high = elbow := same_xy e.axis (by
        rw [e.step_along.1,zero]; cases e.axis <;> rfl)
        (by rw [e.step_along.2,y]; cases e.axis <;> rfl)
      have same := (h.elbowOnly _ _ wire (.inr atEnd.symm)).2
      exact False.elim (e.distinct_ends (same.trans atEnd.symm))
    omega
  exact same_xy e.axis (by rw [x1]; cases e.axis <;> rfl) (by rw [y]; cases e.axis <;> rfl)

theorem bend_clear (h : Spec r n) (scale : r.size.L = width r.plan.depth m) :
    Away (bend r.plan.depth m) (Field r r.P false) := by
  rintro x seed ⟨p,⟨e,⟨wire,_⟩,run⟩,big⟩
  have bd := Stair.bend_bound seed
  rw [← scale] at bd
  have depth : 4 ≤ (r.plan.depth:Int) := by have := r.plan.large; unfold Physical.RootPlan.depth; omega
  have pos : 4 ≤ across e.axis x ∧ across e.axis x ≤ r.size.L+7 ∧
      along e.axis x ≤ r.size.L+7 := by
    cases e.axis <;> simp [along,across] <;> omega
  have eq := track_axes h wire run big pos.1 pos.2.1 pos.2.2
  have line := run.2.2.1
  have ap := (big_dir e.axis p x).mp big
  have xf : along e.axis elbow = 1 := by cases e.axis <;> rfl
  have diff : elbow ≠ source := by decide
  simp [front,baseX,eq,xf,diff,Scale.row_one] at line
  omega

def mainDoors (r : Kit) (m : Nat) (p : Cell) (d : Side) :=
  ∃ i, p = exitPos r.plan.depth m i ∧ d = mainSide i

theorem step_main (scale : r.size.L = width r.plan.depth m) (i : Bool) :
    step (exitPos r.plan.depth m i) (mainSide i) = bendPort r i := by
  cases i <;> simp [exitPos,mainSide,step,Lattice.east,Lattice.south,coord,bendPort,scale] <;> omega

theorem main_source (h : Spec r n) (scale : r.size.L = width r.plan.depth m) :
    Source (Field r r.P false) (bend r.plan.depth m) (mainDoors r m) := by
  refine ⟨Stair.bend_legal _ _,?_,bend_clear h scale,?_⟩
  · rintro _ _ ⟨i,rfl,rfl⟩
    rw [step_main scale]
    exact ⟨(Stair.bend_free _ _).2.2 _,_,⟨h.joins i,by rw [inactive_main h];trivial⟩,bend_start h i _⟩
  · rintro _ _ ⟨i,rfl,rfl⟩ y big
    apply (Stair.bend_occ _ _ _).mpr
    have last : (Stair.arm r.plan.depth m i).last = exitPos r.plan.depth m i :=
      (Stair.arm_band _ _ _).last
    have hit : (Stair.arm r.plan.depth m i).occ y :=
      ⟨_,last ▸ (Stair.arm r.plan.depth m i).last_origin,big⟩
    cases i
    · exact .inl (.inr hit)
    exact .inr hit

theorem main_growth (h : Spec r n) (scale : r.size.L = width r.plan.depth m) :
    Grows (Field r r.P false) (mainDoors r m) := by
  intro P seed flood
  apply fill_main h flood
  intro i
  rw [← step_main scale]
  exact seed _ _ ⟨_,rfl,rfl⟩

structure Trunk (r : Kit) where
  count : Nat
  shell : Mosaic
  wire : List Hop
  scale : r.size.L = width r.plan.depth count
  built : Build (bend r.plan.depth count) (mainDoors r count)
    (Field r r.P false) (Field r r.P false) shell
  wound : shell.Wound wire

theorem trunk_body (h : Spec r n) : Nonempty (Trunk r) := by
  obtain ⟨m,scale⟩ := h.stairs
  obtain ⟨shell,built⟩ := generate (main_source h scale) (fun _ hp => Field.aligned hp)
    (main_growth h scale) (Field.bounded h _ _)
  obtain ⟨wire,wound⟩ := Mosaic.wind built.legal
  exact ⟨⟨m,shell,wire,scale,built,wound⟩⟩

theorem printed_none (absence : r.post j = none)
    (hit : Grid.Printed r.drawing r.plan r.size x j) : r.raw.Stamped j x := by
  obtain ⟨p,q,wire,valid⟩ := hit
  refine ⟨p,q,wire,valid,?_⟩
  intro u post
  change r.post j = some u at post
  simp [absence] at post

theorem stamp_print (hit : r.raw.Stamped j x) :
    Grid.Printed r.drawing r.plan r.size x j := by
  obtain ⟨p,q,wire,valid,_⟩ := hit
  exact ⟨p,q,wire,valid⟩

namespace Trunk
variable (t : Trunk r)

theorem first (i : Bool) (h : Spec r n) :
    t.shell.Free (r.plan.depth,r.plan.depth) (if i then .west else .north) := by
  apply t.built.keep
  · have q := Stair.bend_free r.plan.depth t.count
    cases i
    · exact q.1
    · exact q.2.1
  · intro mem
    have tile : Big ((r.plan.depth:Int),r.plan.depth) (r.plan.depth,r.plan.depth) :=
      by simp [Big]; omega
    exact bend_clear h t.scale _ ((Stair.bend_occ _ _ _).mpr (.inl (.inl tile))) ⟨_,mem,tile⟩
  rintro ⟨k,_,eq⟩
  cases k <;> cases i <;> contradiction

theorem packed : Packed (net t.wire) := t.wound.packed t.built.legal

theorem occupied (loc : Foot (Field r r.P false) x) : Has (net t.wire) x :=
  (t.wound.cover _).mpr ((t.built.points _).mpr (.inr loc))

theorem inhabited : ∃ m, Unit.box m ∈ net t.wire := by
  apply space_has_box (x := (r.plan.depth,r.plan.depth))
  apply (t.wound.cover _).mpr
  apply (t.built.points _).mpr
  exact .inl ((Stair.bend_occ _ _ _).mpr (.inl (.inl (by simp [Big]; omega))))

theorem printed (h : Spec r n) (hit : Has (net t.wire) x) : On n x ∧ r.raw.Stamped r.P x := by
  have inShell := (t.wound.cover _).mp hit
  rcases (t.built.points _).mp inShell with seed | ordinary
  · refine ⟨?_,printed_none (inactive_main h) ⟨_,_,h.bent,.trunk t.scale seed⟩⟩
    have range := Stair.bend_bound seed
    rw [← t.scale] at range
    have room := h.room
    rw [on_iff]
    omega
  exact ⟨Field.fit h ordinary,field_stamp h ordinary⟩

#print axioms trunk_body
#print axioms first
#print axioms inhabited
#print axioms printed
end Trunk

-- MARKER
end Upper.Forge
