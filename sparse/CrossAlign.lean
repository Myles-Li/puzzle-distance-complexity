-- 合并小段的时钟与每一实槽的余类相符。端点账单直接引用压平的参考格。
import sparse.CrossSlot
namespace Ticket.Fold
open SlideCore SharedGrid Freight MultiMatch
open SharedLine (total total_mono total_change total_reverse total_add total_mul total_const)
variable {k R G Z i j t x y r l M h K b s n P J Q N a u v c d : Nat}
    {T U : Tree M h} {src dst : Perm M} {q p : Stub}

open Rated.Mixed
open Rated (seatRef macroId minorId Assignment cornerAt)

theorem residue_ref (z : Setup k R J Q) (e : q.valid k R (rounds R Q)) (b s : Nat) :
    flatRef k b R s (place k R Q q)=base k b s q.cell (minor R Q q) := by
  have i := coord_lt e.2.2.2
  have t := (residue_ok z e).1
  simp only [flatRef,macroId,minorId,place,bmod i,bdiv i,coord_eq e.2.2.2,
    bmod (coord_lt t),coord_eq t]

theorem original_ref (z : Setup k R J Q) (e : q.valid k R (rounds R Q)) (b s : Nat) :
    seatRef k b R s (place k R Q q)=cornerAt b s q.cell (minor R Q q) := by
  have i := coord_lt e.2.2.2
  have t := (residue_ok z e).1
  simp only [seatRef,macroId,minorId,place,bmod i,bdiv i,coord_eq e.2.2.2,
    bmod (coord_lt t),coord_eq t]

theorem label_ref (z : Setup k R J Q) (e : q.valid k R (rounds R Q)) :
    labelAt (partition R Q z.stages) (fun y => pins z.width (y/J)) q=minor R Q q := by
  simp only [labelAt,part_phase z.stages z.count e.1]
  rfl

theorem front_eq (z : Setup k R J Q) (hi : i<quota k R Q) (b s : Nat) :
    front (partition R Q z.stages) k J b s (pins z.width) i =
      flatRef k b R s (slot k R Q i) := by
  rw [slot,residue_ref z (z.data hi),front,home,label_ref z (z.data hi)]

theorem back_eq (z : Setup k R J Q) (hi : i<quota k R Q) (b s : Nat) :
    back (partition R Q z.stages) k J b s (pins z.width) i =
      base k b s (decode k R i).cell (minor R Q (odd (decode k R i))) := by
  rw [back,home,label_ref z (odd_ok (z.data hi))]
  rfl

theorem Tour.assignment (z : Setup k R J Q)
    (w : Tour (partition R Q z.stages) k R (quota k R Q) M) :
    Assignment (quota k R Q) (fun i => slot k R Q (w.left i)) :=
  ⟨fun _ hi => z.slots.1 _ (w.inLeft _ hi),
    fun _ _ hi hj eq => w.left.sep _ _ (Nat.lt_of_lt_of_le hi w.space)
      (Nat.lt_of_lt_of_le hj w.space)
      (z.slots.2 _ _ (w.inLeft _ hi) (w.inLeft _ hj) eq)⟩

theorem Tour.aligned (z : Setup k R J Q)
    (w : Tour (partition R Q z.stages) k R (quota k R Q) M)
    (hi : i<quota k R Q) (b s : Nat) :
    (w.trip (pins z.width) z.stages (show blocks R J=phases R*J from rfl)).U b s i=
      flatRef k b R s (slot k R Q (w.left i)) := by
  rw [w.fromFront _ _ _ hi]
  exact front_eq z (w.inLeft _ hi) b s

#print axioms Tour.aligned
end Ticket.Fold

