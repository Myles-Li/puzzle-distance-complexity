-- SPDX-License-Identifier: MIT
-- 每根角支生成一次拼圈，两个根方向只在未从根接入的那一端增加两颗星。
import Dogleg
import GridChannels

namespace Upper.Forge
open TileCharge Lattice Pipe Units
open Grid (Kit Post Lane Scale)
open Physical (coord along across)
open Corner (flip flip_flip mirror endBlock)
open Bend (adjusted)

variable {r : Kit} {n j : Nat} {i b : Bool} {x p : Cell} {m : Mark}

theorem boundary_clear (h : Spec r n) (x : Cell)
    (a : x.1 < 12*r.size.R + 20) (c : x.2 < 12*r.size.R + 20) :
    ¬ Foot (Field r j false) x := by
  rintro ⟨p,⟨e,⟨wire,_⟩,run⟩,big⟩
  have thick := r.size.thick
  have wide := r.size.wide
  have xa : along e.axis x < 12*r.size.R+20 ∧ across e.axis x < 12*r.size.R+20 := by
    cases e.axis <;> simp [along,across] <;> omega
  obtain ⟨lx,ly,_⟩ := h.inside _ _ wire
  have nonneg := axle e.axis _ ⟨lx,ly⟩
  obtain ⟨a,q,_⟩ := track_bounds h run big
  have zero (v : Int) (nn : 0 ≤ v) (lt : r.size.row v < 12*r.size.R+20) : v = 0 := by
    have lo := nonneg_row r.size nn
    apply r.size.snap
    · rw [Scale.row_zero]; omega
    rw [Scale.row_zero]; omega
  have origin : e.low = Coarse.source := by
    apply same_xy e.axis
    · have eq := zero _ nonneg.1 (by omega)
      rw [eq];cases e.axis <;> rfl
    have eq := zero _ nonneg.2 (by omega)
    rw [eq]; cases e.axis <;> rfl
  have frontAt := run.2.2.1
  have first : along e.axis Coarse.source = 0 := by cases e.axis <;> rfl
  simp [front,baseX,origin,first,Scale.row_zero] at frontAt
  have point := (big_dir e.axis _ _).mp big
  omega

theorem clear_local (h : Spec r n) (x : Cell)
    (a : x.1 < 12*r.size.R + 20) (c : x.2 < 12*r.size.R + 20) :
    ¬ Foot (reflect i (Field r j false)) x := by
  rw [reflect_foot]
  exact boundary_clear h _ (by cases i <;> assumption) (by cases i <;> assumption)

def armDoors (r : Kit) (p : Cell) (d : Side) :=
  p = (12*r.size.R+16,0) ∧ d = .east

theorem step_arm (r : Kit) (i : Bool) :
    step (12*r.size.R+16,0) .east = flip i (armPort r i) := by
  rw [armPort,flip_coord]
  simp [step,east]
  omega

theorem arm_source (h : Spec r n) (i : Bool) :
    Source (reflect i (Field r (r.Q i) false)) (adjusted r i).mesh (armDoors r) := by
  have shape := Bend.shift h i
  refine ⟨Path.legal shape.legal,?_,?_,?_⟩
  · rintro _ _ ⟨rfl,rfl⟩
    rw [step_arm r i]
    exact ⟨shape.free.2,reflect_iff.mpr ⟨_,⟨h.forks i,by rw [inactive_head h];trivial⟩,arm_start h i _⟩⟩
  · intro x hit
    have bounds := shape.area _ ((Path.mesh_occ _ _).mp hit)
    have thick := r.size.thick
    exact clear_local h x (by omega) (by omega)
  · rintro _ _ ⟨rfl,rfl⟩ _ big
    exact shape.outlet big

theorem arm_growth (h : Spec r n) (i : Bool) :
    Grows (reflect i (Field r (r.Q i) false)) (armDoors r) := by
  intro P fromSeed move x hit
  have q := fromSeed _ _ ⟨rfl,rfl⟩
  rw [step_arm r i] at q
  have go := fill_arm h (reflect_flood move) (i := i) q (flip i x) hit
  exact reflect_iff.mp go

structure Arm (r : Kit) (i : Bool) where
  shell : Mosaic
  wire : List Hop
  built : Build (adjusted r i).mesh (armDoors r) (reflect i (Field r (r.Q i) false))
    (reflect i (Field r (r.Q i) false)) shell
  wound : shell.Wound wire

theorem arm_body (h : Spec r n) (i : Bool) : Nonempty (Arm r i) := by
  obtain ⟨shell,built⟩ := generate (arm_source h i) (grid_reflected _) (arm_growth h i)
    (bounded_reflected h _ _ _)
  obtain ⟨wire,wound⟩ := Mosaic.wind built.legal
  exact ⟨⟨shell,wire,built,wound⟩⟩

namespace Arm
variable (t : Arm r i)

def materials (b : Bool) := Corner.branch (r.plan.tip i) i b t.wire

theorem foot (h : Spec r n) (x : Cell) (g : Big (endBlock (r.plan.tip i)) x) : t.shell.Occ x :=
  (t.built.points _).mpr (.inl ((Bend.shift h i).foot g))

theorem west (h : Spec r n) : t.shell.Free (endBlock (r.plan.tip i)) .west := by
  apply t.built.keep _ _ (Bend.shift h i).free.1
  · intro bad
    have tip := h.small.2.2 i
    have thick := r.size.thick
    exact clear_local h (endBlock (r.plan.tip i)) (by simp [endBlock]; omega) (by simp [endBlock];omega)
      ⟨_,bad,by unfold Big;omega⟩
  intro port
  exact absurd port.2 (by decide)

theorem reserve (h : Spec r n) (x : Cell) (p : t.shell.Occ x) :
    ¬ Corner.reserved (r.plan.tip i) false x := by
  intro overlap
  have tip := h.small.2.2 i
  have thick := r.size.thick
  simp [Corner.reserved,along,across] at overlap
  rcases (t.built.points _).mp p with seed|old
  · have pos := (Bend.shift h i).area _ ((Path.mesh_occ _ _).mp seed)
    omega
  exact clear_local h _ (by omega) (by omega) old

theorem packed (h : Spec r n) (b : Bool) : Packed (t.materials b) :=
  Corner.branch_packed t.wound t.built.legal (t.reserve h) _ _

theorem capital (b : Bool) (mem : m ∈ Corner.capMarks (r.plan.tip i) i) :
    Unit.box m ∈ t.materials b :=
  mem_cat.mpr (.inr (mem_cat.mpr (.inl (List.mem_map.mpr ⟨m,mem,rfl⟩))))

theorem heads (h : Spec r n) (b : Bool) :
    Unit.box (r.heads i).U ∈ t.materials b ∧ Unit.box (r.heads i).N ∈ t.materials b := by
  refine ⟨t.capital _ (by exact List.mem_cons.mpr (.inl rfl)),?_⟩
  change Unit.box (Corner.N (r.plan.tip i) i) ∈ _
  rw [← Corner.head_mark]
  exact mem_cat.mpr (.inl (mirror_in (List.mem_map.mpr ⟨_,t.wound.2.2 _ _ (t.west h),rfl⟩)))

theorem leaves (b : Bool) (mem : m ∈ Corner.leaves (r.plan.tip i) i) :
    Unit.box m ∈ t.materials b :=
  t.capital _ (List.mem_cons.mpr (.inr mem))

theorem dots (hit : Unit.dot x ∈ t.materials b) : b = true ∧ Grid.Stars r.plan i x := by
  rcases mem_cat.mp hit with old|extra
  · exact False.elim (net_no_dot (flipped_dot old))
  rcases mem_cat.mp extra with box|star
  · obtain ⟨_,_,_eq⟩ := List.mem_map.mp box
    contradiction
  cases b
  · contradiction
  exact ⟨rfl,_,star,rfl⟩

end Arm

namespace Arm
variable (t : Arm r i)

theorem occupied (b : Bool) (loc : Foot (Field r (r.Q i) false) x) : Has (t.materials b) x := by
  apply has_cat.mpr
  left
  rw [flipped,t.wound.cover,t.built.points,reflect_foot,flip_flip]
  exact .inr loc

theorem printed (h : Spec r n) (hit : Has (t.materials false) x) :
    On n x ∧ r.raw.Stamped (r.Q i) x := by
  rcases has_cat.mp hit with tube|outer
  · rw [flipped,t.wound.cover,t.built.points,reflect_foot,flip_flip] at tube
    rcases tube with seed | old
    · exact ⟨Bend.on_grid h seed,printed_none (inactive_head h i)
        ⟨_,_,h.forks i,Bend.on_lane h seed⟩⟩
    exact ⟨Field.fit h old,field_stamp h old⟩
  have cap : Grid.CapCell r.plan i x := by
    rcases has_cat.mp outer with ⟨u,mem,occ⟩ | empty
    · obtain ⟨m,hm,rfl⟩ := List.mem_map.mp mem
      exact ⟨m,hm,occ⟩
    obtain ⟨_,empty,_⟩ := empty
    contradiction
  refine ⟨?_,printed_none (inactive_head h i) ⟨_,_,h.forks i,.head cap⟩⟩
  have area := cap.hull
  have low := r.plan.tip_lo i
  have sc := r.plan.large
  have upper := h.small.2.2 i
  have room := h.room
  have wide := r.size.wide
  have thick := r.size.thick
  rw [on_iff]
  cases i <;> simp [along,across] at area <;> omega

#print axioms arm_body
#print axioms packed
#print axioms heads
#print axioms dots
#print axioms printed
#print axioms occupied

end Arm

-- MARKER
end Upper.Forge
