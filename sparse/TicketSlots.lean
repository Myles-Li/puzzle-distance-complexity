-- 证明有序票恢复大箱、角色、票号和时段，因而槽分配互异。
import sparse.TicketSeason
namespace Ticket
open SlideCore SharedGrid Freight MultiMatch Rated RatedLine
variable {k W G i j t x y r l M h K b s R N J P n c : Nat} {q p : Stub}

theorem unpack (lo : x<k) (hi : y<k) (eq : block k i x=block k j y) : i=j ∧ x=y := by
  have u := congrArg (fun m => m/k) eq
  have v := congrArg (fun m => m%k) eq
  simp only [bdiv lo,bdiv hi] at u
  simp only [bmod lo,bmod hi] at v
  exact ⟨u,v⟩

theorem SlotData.inject (a : SlotData q k R J W) (d : SlotData p k R J W)
    (eq : q.slot k R J W=p.slot k R J W) : q=p := by
  have u := side_both a.right (q.burst/J) q.owner
  have v := side_both d.right (p.burst/J) p.owner
  have qv := a.base
  have pv := d.base
  unfold Stub.slot at eq
  obtain ⟨m,c⟩ := unpack (coord_lt qv.2.2.2) (coord_lt pv.2.2.2) eq
  obtain ⟨m,f⟩ := unpack u.1 v.1 m
  obtain ⟨m,l⟩ := unpack u.2 v.2 m
  obtain ⟨m,e⟩ := unpack qv.2.2.1 pv.2.2.1 m
  obtain ⟨t,r⟩ := unpack qv.2.1 pv.2.1 m
  have firstEq := period_id ((Nat.div_lt_iff_lt_mul a.blocks).mpr
    (show q.burst<phases R*J from qv.1)) q.owner
  have lastEq := period_id ((Nat.div_lt_iff_lt_mul d.blocks).mpr
    (show p.burst<phases R*J from pv.1)) p.owner
  rw [f,l,r] at firstEq
  have v := firstEq.symm.trans lastEq
  have stage := bmake q.burst J
  rw [v,t,bmake] at stage
  exact one_stub stage.symm r e
    ((coord_eq qv.2.2.2).symm.trans ((congrArg (square k) c).trans (coord_eq pv.2.2.2)))

def quota (k R J W : Nat) := seats k R (quantity R J W)
def slot (k R J W i : Nat) := (decode k W i).slot k R J W
structure Setup (k R J W : Nat) : Prop where
  columns : 0<k
  width : 0<R
  stages : 0<J
  capacity : 0<W

theorem Setup.full (z : Setup k R J W) : Full k W (bursts R J) :=
  ⟨z.columns,z.capacity,Nat.mul_pos (phasePos z.width) z.stages⟩

theorem Setup.data (z : Setup k R J W) (hi : i<quota k R J W) :
    SlotData (decode k W i) k R J W :=
  ⟨z.full.stub (Nat.lt_of_lt_of_eq hi (lengths k R J W)),z.width,z.stages⟩

theorem Setup.slots (z : Setup k R J W) : Assignment (quota k R J W) (slot k R J W) :=
  ⟨fun _ hi => (z.data hi).less,
    fun _ _ hi hj eq => stub_unique ((z.data hi).inject (z.data hj) eq)⟩

theorem View.assignment (z : Setup k R J W)
    (v : View k W (bursts R J) (quota k R J W) M) :
    Assignment (quota k R J W) (fun i => slot k R J W (v.left i)) :=
  ⟨fun _ hi => z.slots.1 _ (v.inLeft _ hi),
    fun _ _ hi hj eq => v.left.sep _ _ (Nat.lt_of_lt_of_le hi v.space)
      (Nat.lt_of_lt_of_le hj v.space)
      (z.slots.2 _ _ (v.inLeft _ hi) (v.inLeft _ hj) eq)⟩

theorem View.aligned (z : Setup k R J W)
    (v : View k W (bursts R J) (quota k R J W) M) (hi : i<quota k R J W) (b s : Nat) :
    (v.trip (period z.width) z.stages (show bursts R J=phases R*J from rfl)).U b s i=
      seatRef k b R s (slot k R J W (v.left i)) := by
  rw [v.fromFront _ _ _ hi]
  exact ((z.data (v.inLeft i hi)).reference b s).symm

#print axioms Setup.slots
#print axioms View.aligned
end Ticket
