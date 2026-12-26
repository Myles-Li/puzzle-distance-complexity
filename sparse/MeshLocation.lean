-- 横线与纵线各自把当前期的注入点、终点拉到微箱的固定基准点附近。
import sparse.MeshSeason
namespace Rated
open SlideCore SharedGrid SharedLine.Spot TimedDrain
variable {k b R s d i j t r u v x y l a c n : Nat}
    {f : Plane k b} {m : Map} {e : Leg} {g h : Season R}

theorem row_dist (i y : Nat) (ht : t<4) (c : Nat) :
    dist (block b i (c*s),y) (block b i (peg s c t),y)≤20 := by
  simp only [dist,block,peg];omega

theorem col_dist (f : Plane k b) (i j : Nat) (ht : t<4) (c : Nat) (xD : x<b-4) :
    dist (block b i x,block b j (c*s))
      (place f.h (block (b-4) i x),block b j (peg s c t))≤24 := by
  rw [f.h.here _ xD]
  have a := (Rated.rows f.h i).near x
  simp only [dist,block,peg];omega

theorem same_start (w : FitsWidth k d R s) (ok : e.on k R) :
    e.number d s/4=e.index ∧ e.number d s%4/2=e.role ∧ e.number d s%4<4 ∧
    e.inlet d s<k*d ∧ e.endpt d s<k*d := by
  have h := e.ident ok.2.1 d s
  exact ⟨h.1,h.2.1,by omega,(Leg.data w ok).2⟩

variable {z : CargoArc}

theorem CargoArc.rowNear (ok : z.valid k) (g : Season R) (q : Mesh k b R s) :
    dist (z.U g b s) (rowPoint (g.plot q) ((z.row g).stop k b s))≤20 ∧
    dist (z.Elbow g b s) (rowPoint (g.plot q) ((z.row g).start k b s))≤20 := by
  obtain ⟨l,r,t,lo,hi⟩ := same_start q.wide (horizontal ok g)
  rw [Leg.stop,Leg.start,row_value _ hi,row_value _ lo]
  simp only [startRow,Season.plot,fittedAxis,l,r]
  exact ⟨row_dist _ _ t _,row_dist _ _ t _⟩

theorem CargoArc.colNear (ok : z.valid k) (g : Season R) (q : Mesh k b R s) :
    dist (z.T g b s) (colPoint (g.plot q) ((z.col g).stop k (b-4) s))≤24 ∧
    dist (z.Elbow g b s) (colPoint (g.plot q) ((z.col g).start k (b-4) s))≤24 := by
  obtain ⟨l,r,t,lo,hi⟩ := same_start q.narrow (vertical ok g)
  rw [Leg.stop,Leg.start,col_value _ hi,col_value _ lo]
  simp only [startRow,Season.plot,fittedAxis,l,r]
  exact ⟨col_dist (g.plot q) _ _ t _ (q.narrow.place (g.dstOk z.role).1),
    col_dist (g.plot q) _ _ t _ (q.narrow.place (g.srcOk z.role).1)⟩

theorem row_shifted (q : Mesh k b R s) (g h : Season R) (i : Nat) :
    dist (rowPoint (g.plot q) i) (rowPoint (h.plot q) i)≤b := by
  have v := shifted (g.plot q).h (h.plot q).h (lane (k*b) i/4)
    (show lane (k*b) i%4<4 by omega)
  simp only [rowPoint,dist];omega

theorem col_shifted (q : Mesh k b R s) (g h : Season R) (i : Nat) :
    dist (colPoint (g.plot q) i) (colPoint (h.plot q) i)≤b+4 := by
  have v := shifted (g.plot q).v (h.plot q).v (lane (k*(b-4)) i/4)
    (show lane (k*(b-4)) i%4<4 by omega)
  have w := stable (g.plot q).h (h.plot q).h (offset (k*(b-4)) i)
  simp only [colPoint,dist];omega

theorem CargoArc.rowStop (ok : z.valid k) (seq : Nat → Season R) (q : Mesh k b R s) (i j : Nat) :
    dist (z.U (seq i) b s) (rowPoint ((seq j).plot q) ((z.row (seq i)).stop k b s))≤
      24+(if i=j then 0 else b+4) := by
  have e := (rowNear ok (seq i) q).1
  split
  · rename_i eq;subst j;omega
  exact Nat.le_trans (triangle _ _ _) (Nat.add_le_add (Nat.le_trans e (by omega))
    (Nat.le_trans (row_shifted q _ _ _) (by omega)))

theorem CargoArc.colStop (ok : z.valid k) (seq : Nat → Season R) (q : Mesh k b R s) (i j : Nat) :
    dist (z.T (seq i) b s) (colPoint ((seq j).plot q) ((z.col (seq i)).stop k (b-4) s))≤
      24+(if i=j then 0 else b+4) := by
  have e := (colNear ok (seq i) q).1
  split
  · rename_i eq;subst j;omega
  exact Nat.le_trans (triangle _ _ _) (Nat.add_le_add e (col_shifted q _ _ _))

#print axioms CargoArc.rowStop
#print axioms CargoArc.colStop
end Rated
