-- 承运清单的双向计时，横线反读，竖线顺读。
import sparse.MeshLocation
namespace Rated
open SlideCore SharedGrid SharedLine.Spot TimedDrain RatedLine
variable {k b R s d i j t r u v x y l a c n N P : Nat} {safe : Cell → Prop}

structure Trip (k R N P : Nat) where
  arc : Nat → CargoArc
  seq : Nat → Season R
  time : Dest
  valid : ∀ j, j<N → (arc j).valid k
  bound : ∀ j, j<N → time j<P
  up : ∀ j, j<N → time j≤time (j+1)
  last : time N≤P

def rev (N j : Nat) := N-1-j
theorem rev_lt (h : j<N) : rev N j<N := by unfold rev;omega
theorem rev_pair (h : j<N) : rev N (rev N j)=j := by unfold rev;omega
theorem rev_exact (h : j<N) : N-rev N j=j+1 := by unfold rev;omega

namespace Trip
variable (w : Trip k R N P)

def T (b s j : Nat) := (w.arc j).T (w.seq (w.time j)) b s
def U (b s j : Nat) := (w.arc j).U (w.seq (w.time j)) b s
def reflect (j : Nat) := rev P (w.time (rev N j))
def legH (j : Nat) := (w.arc (rev N j)).row (w.seq (w.time (rev N j)))
def legV (j : Nat) := (w.arc j).col (w.seq (w.time j))
def Xh (b s j : Nat) := (w.legH j).start k b s
def Dh (b s j : Nat) := (w.legH j).stop k b s
def Xv (b s j : Nat) := (w.legV j).start k (b-4) s
def Dv (b s j : Nat) := (w.legV j).stop k (b-4) s

theorem horiz (q : Mesh k b R s) : Fleets (w.Xh b s) (w.Dh b s) N (4*k) (k*b) :=
  leg_fleets q.wide (fun _ h => CargoArc.horizontal (w.valid _ (rev_lt h)) _)
theorem vert (q : Mesh k b R s) : Fleets (w.Xv b s) (w.Dv b s) N (4*k) (k*(b-4)) :=
  leg_fleets q.narrow (fun _ h => CargoArc.vertical (w.valid _ h) _)

theorem route (q : Mesh k b R s) (hj : j<N) :
    SlideNet.straight N (w.Xh b s) (w.Dh b s) (w.Xv b s) (w.Dv b s) j ≤
      dist (w.U b s j) (w.T b s j) + 1 := by
  have eq := CargoArc.close (w.valid j hj) (w.seq (w.time j)) q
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
  fits : k*b<n
  avoids : Secured s slots
  source : ∀ j, j<N → ∀ i,
    dist (w.U b s j) (slots.draw (w.plot q i) n (j+1)) ≤ nearPrice s + lossH (rev N j)
  dest : ∀ j, j<N → ∀ i,
    dist (w.T b s j) (slots.draw (w.plot q i) n j) ≤ nearPrice s + lossV j

variable {w} {q : Mesh k b R s} (p : Packing w n b s q)

noncomputable def Packing.layout (i : Nat) := p.slots.draw (w.plot q i) n
noncomputable def Packing.phase (i : Nat) := flats N (full k b) (p.layout i)
  (rateAt (nearPrice s) (oldPrice b) w.reflect p.lossH (rev P i))
  (rateAt (nearPrice s) (oldPrice b) w.time p.lossV i) 98
noncomputable def Packing.current (j : Nat) := p.phase (w.time j)

theorem Packing.frame (i : Nat) :
    Frame n N (full k b) (thinSize k b) (clearSquare k b R s) (p.layout i) :=
  q.frame p.fits p.avoids ((w.seq i).covered q)
theorem Packing.began : (p.current 0).blank 0=SlideCore.corner n :=
  p.slots.corner (w.plot q (w.time 0)) n
theorem Packing.rows (i : Nat) : HCurve (w.plot q i) (p.phase i).h :=
  p.slots.horizontal _
theorem Packing.cols (i : Nat) : VCurve (w.plot q i) (p.phase i).v :=
  p.slots.vertical _

theorem Packing.hvalid (i : Nat) (a : SharedLine.Spot) (ok : Valid N (full k b) a) :
    inside n ((p.phase i).h a) :=
  (p.frame i).good.valid _ (Rated.hvalid ok)

theorem Packing.vvalid (i : Nat) (a : SharedLine.Spot) (ok : Valid N (thinSize k b) a) :
    inside n ((p.phase i).v a) :=
  (p.frame i).good.valid _ (Rated.vvalid ok)

#print axioms route
#print axioms Packing.frame
end Trip
end Rated
