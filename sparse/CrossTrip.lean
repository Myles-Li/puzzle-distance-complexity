-- 承运清单的双向计时，源线反读、终端线顺读，均有横竖两类。
import sparse.CrossNear
namespace Rated.Mixed
open SlideCore SharedGrid SharedLine.Spot TimedDrain RatedLine
variable {k b R s d i j t r u v x y l a c n N P : Nat} {safe : Cell → Prop}

structure Trip (k R N P : Nat) where
  arc : Nat → Arc
  seq : Nat → Pin R
  time : Dest
  valid : ∀ j, j<N → (arc j).valid k R
  bound : ∀ j, j<N → time j<P
  up : ∀ j, j<N → time j≤time (j+1)
  last : time N≤P

namespace Trip
variable (w : Trip k R N P)

def T (b s j : Nat) := (w.arc j).T (w.seq (w.time j)) k b s
def U (b s j : Nat) := (w.arc j).U (w.seq (w.time j)) k b s
def reflect (j : Nat) := rev P (w.time (rev N j))
def legH (j : Nat) := (w.arc (rev N j)).initial (w.seq (w.time (rev N j))) k
def legV (j : Nat) := (w.arc j).final (w.seq (w.time j)) k
def Xh (b s j : Nat) := (w.legH j).start k (b-4) s
def Dh (b s j : Nat) := (w.legH j).stop k (b-4) s
def Xv (b s j : Nat) := (w.legV j).start k (b-4) s
def Dv (b s j : Nat) := (w.legV j).stop k (b-4) s

theorem horiz (q : Mesh k b R s) : Fleets (w.Xh b s) (w.Dh b s) N (4*k) (k*(b-4)) :=
  leg_fleets q.narrow (fun _ h => Arc.initial_ok (w.valid _ (rev_lt h)) _)
theorem vert (q : Mesh k b R s) : Fleets (w.Xv b s) (w.Dv b s) N (4*k) (k*(b-4)) :=
  leg_fleets q.narrow (fun _ h => Arc.final_ok (w.valid _ h) _)

theorem route (q : Mesh k b R s) (hj : j<N) :
    SlideNet.straight N (w.Xh b s) (w.Dh b s) (w.Xv b s) (w.Dv b s) j ≤
      dist (w.U b s j) (w.T b s j) + 1 := by
  have eq := Arc.close (w.valid j hj) (w.seq (w.time j)) q
  unfold SlideNet.straight Xh Dh Xv Dv legH legV
  rw [show rev N (N-1-j)=j from rev_pair hj]
  exact eq

def plot (q : Mesh k b R s) (i : Nat) := (w.seq i).plot q
def nearPrice (s : Nat) := 2*s+24
def oldPrice (b : Nat) := b+4

structure Packing (n b s : Nat) (q : Mesh k b R s) where
  slots : SlotPlan k b N
  lossH : Dest
  lossV : Dest
  oldH : Dest
  oldV : Dest
  capH : ∀ j, j<N → lossH j≤4*b+oldH j
  capV : ∀ j, j<N → lossV j≤4*b+oldV j
  fits : k*b<n
  avoids : Secured s slots
  source : ∀ j, j<N → ∀ i,
    dist (w.U b s j) (slots.draw (w.plot q i) n (j+1)) ≤ nearPrice s + lossH (rev N j)
  dest : ∀ j, j<N → ∀ i,
    dist (w.T b s j) (slots.draw (w.plot q i) n j) ≤ nearPrice s + lossV j

variable {w} {q : Mesh k b R s} (p : Packing w n b s q)

noncomputable def Packing.layout (i : Nat) := field p.slots (w.plot q i) n
noncomputable def Packing.phase (i : Nat) := flats N (thinSize k b) (p.layout i)
  (rateAt (nearPrice s) (oldPrice b) w.reflect p.lossH (rev P i))
  (rateAt (nearPrice s) (oldPrice b) w.time p.lossV i) 98
noncomputable def Packing.current (j : Nat) := p.phase (w.time j)

theorem Packing.frame (i : Nat) :
    Frame n N (thinSize k b) (thinSize k b) (clearSquare k b R s) (p.layout i) :=
  Mixed.frame q p.fits p.avoids ((w.seq i).covered q)
theorem Packing.began : (p.current 0).blank 0=SlideCore.corner n :=
  by
    change field _ _ _ _=_
    rw [field,if_pos (Nat.zero_le _),SlotPlan.corner]
theorem Packing.rows (i : Nat) : Curve (w.plot q i) true (p.phase i).h :=
  fun _ li hi => left_point _ _ _ li hi
theorem Packing.cols (i : Nat) : Curve (w.plot q i) false (p.phase i).v :=
  fun _ li _ => right_point _ _ _ li

theorem Packing.hvalid (i : Nat) (a : SharedLine.Spot) (ok : Valid N (thinSize k b) a) :
    inside n ((p.phase i).h a) :=
  (p.frame i).good.valid _ (Rated.hvalid ok)

theorem Packing.vvalid (i : Nat) (a : SharedLine.Spot) (ok : Valid N (thinSize k b) a) :
    inside n ((p.phase i).v a) :=
  (p.frame i).good.valid _ (Rated.vvalid ok)

#print axioms route
#print axioms Packing.frame
end Trip
end Rated.Mixed


