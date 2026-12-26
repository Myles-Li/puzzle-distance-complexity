-- 在同一套实格布局上验证两方向全部时段的取放、局部跳跃与拐角费用。
import sparse.CrossTrip
namespace Rated.Mixed.Trip.Packing
open SlideCore SharedGrid SharedLine.Spot TimedDrain RatedLine
variable {k b R s d i j t r u v x y l a c n N P : Nat}
    {w : Trip k R N P} {q : Mesh k b R s} (p : Packing w n b s q)

theorem shift {u : Bool} {Y : Cell} {j i l : Nat} (G : Nat → Plane k b)
    (near : dist Y (point (G j) u l) ≤ 24) :
    dist Y (point (G i) u l) ≤ 24+(if j=i then 0 else b+4) := by
  split
  · rename_i e;subst i;exact near
  exact Nat.le_trans (triangle _ _ _) (Nat.add_le_add near (point_cost _ _ _ _))

theorem rowDock (ip : i<P) :
    Dock n N (4*k) (k*(b-4)) (clearSquare k b R s) (w.Xh b s) (w.Dh b s)
      w.reflect p.lossH (fun j => w.U b s (rev N j)) (nearPrice s) (oldPrice b)
      (rev P i) (p.phase i).h := by
  have price : 24≤nearPrice s := by unfold nearPrice;omega
  have z := w.horiz q
  refine ⟨(p.rows i).reach z.1,q.large p.fits,by omega,p.hvalid i,?_,?_,?_,?_⟩
  · intro j hj
    exact q.pair p.fits (w.valid _ (rev_lt hj)).1 (stamp_lt _ _ (Arc.bounds (w.valid _ (rev_lt hj)) (w.seq (w.time (rev N j)))).1) (by omega)
  · intro j hj
    have l := p.source _ (rev_lt hj) i
    rw [rev_pair hj,show rev N j+1=N-j by unfold rev;omega] at l
    change dist _ (field _ _ _ (N-j))≤_
    rw [field,if_pos (Nat.sub_le N j)]
    exact l
  · intro j hj
    have d := z.endValid hj
    rw [p.rows i _ d.1 d.2]
    have cost := shift (i:=i) (j:=w.time (rev N j)) (w.plot q)
      (initial_near (w.valid _ (rev_lt hj)) (w.seq (w.time (rev N j))) q).1
    have eq : (w.reflect j=rev P i) ↔ w.time (rev N j)=i := by
      have := w.bound _ (rev_lt hj)
      unfold reflect rev
      unfold rev at *
      omega
    simp only [eq]
    exact Nat.le_trans cost (Nat.add_le_add_right price _)
  intro j l hj lo hi no
  obtain ⟨x,y,eq⟩ := z.adjacent hj lo hi
  exact (p.rows i).skipped q p.fits ((w.seq i).covered q) z.1 x y eq no

theorem colDock (i : Nat) :
    Dock n N (4*k) (k*(b-4)) (clearSquare k b R s) (w.Xv b s) (w.Dv b s)
      w.time p.lossV (w.T b s) (nearPrice s) (oldPrice b) i (p.phase i).v := by
  have price : 24≤nearPrice s := by unfold nearPrice;omega
  have z := w.vert q
  refine ⟨(p.cols i).reach z.1,q.large p.fits,by omega,p.vvalid i,?_,?_,?_,?_⟩
  · intro j hj
    exact q.pair p.fits (w.valid _ hj).2.1 (stamp_lt _ _ (Arc.bounds (w.valid j hj) (w.seq (w.time j))).2.1) (by omega)
  · intro j hj
    change dist _ (field _ _ _ j)≤_
    rw [field,if_pos (Nat.le_of_lt hj)]
    exact p.dest j hj i
  · intro j hj
    have d := z.endValid hj
    rw [p.cols i _ d.1 d.2]
    have cost := shift (i:=i) (j:=w.time j) (w.plot q)
      (final_near (w.valid j hj) (w.seq (w.time j)) q).1
    exact Nat.le_trans cost (Nat.add_le_add_right price _)
  intro j l hj lo hi no
  obtain ⟨x,y,eq⟩ := z.adjacent hj lo hi
  exact (p.cols i).skipped q p.fits ((w.seq i).covered q) z.1 x y eq no

theorem bend (hj : j<N) :
    SlideNet.Aux n (clearSquare k b R s)
      ((p.current j).v (wire (w.Xv b s j)))
      ((p.current j).h (wire (w.Xh b s (rev N j)))) 98 := by
  have h := w.valid _ hj
  have v := (w.vert q).2.1 _ hj
  have r := (w.horiz q).2.1 _ (rev_lt hj)
  have cv : Valid N (thinSize k b) (wire (w.Xv b s j)) := ⟨v.1,Nat.le_trans v.2.1 v.2.2⟩
  have cr : Valid N (thinSize k b) (wire (w.Xh b s (rev N j))) := ⟨r.1,Nat.le_trans r.2.1 r.2.2⟩
  let f := w.seq (w.time j)
  have src := (Arc.bounds h f).2.2
  have localS := stamp_lt k (w.arc j).elbow f.good
  refine q.bend p.fits src localS (p.vvalid _ _ cv) (p.hvalid _ _ cr) (d:=24)
    ?_ ?_ (by omega) (by omega)
  · rw [current,p.cols _ _ cv.1 cv.2]
    exact (final_near h f q).2
  rw [current,p.rows _ _ cr.1 cr.2,Xh,legH,rev_pair hj]
  exact Nat.le_trans (initial_near h f q).2 (by omega)

theorem working (hj : j<N) :
    Good n N (thinSize k b) (thinSize k b) (clearSquare k b R s)
      (plain (w.Xh b s)) (w.Dh b s) (plain (w.Xv b s)) (w.Dv b s) j (p.current j) :=
  (p.frame (w.time j)).goodStage hj ((p.rowDock (w.bound _ hj)).op (w.horiz q))
    ((p.colDock _).op (w.vert q)) (p.bend hj)

#print axioms working
end Rated.Mixed.Trip.Packing


