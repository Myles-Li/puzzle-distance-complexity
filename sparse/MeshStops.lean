-- 起点、第一箱段和终点的精确对齐。严格跨箱方向由大箱顺序唯一确定。
import sparse.MeshStrip
namespace Rated
open SlideCore SharedGrid RatedLine TimedDrain
variable {k b R s d i j t r x y l a c n N P Q J h H sup cap : Nat}
    {e : Leg} {g : Pattern R}

theorem Pattern.start (w : FitsWidth k d R s) (o : e.on k R) (p : g.fits e) :
    e.start k d s=beacon k d (e.number d s) (g.input (sign (e.number d s))*s)
      (oriented k (e.number d s) e.first) := by
  have h : sign (e.number d s)=e.role := (e.ident o.2.1 d s).2.1
  rw [Leg.start,Leg.inlet,beacon_code o.2.2.2.1 (w.place o.2.2.2.2.2.1),h,p.1]

theorem Pattern.stop (w : FitsWidth k d R s) (o : e.on k R) (p : g.fits e) :
    e.stop k d s=g.dest k d s (e.number d s) (oriented k (e.number d s) e.last) := by
  have h : sign (e.number d s)=e.role := (e.ident o.2.1 d s).2.1
  rw [Leg.stop,Leg.endpt,beacon_code o.2.2.2.2.1 (w.place o.2.2.2.2.2.2),Pattern.dest,h,p.2]

theorem Pattern.head (w : FitsWidth k d R s) (o : e.on k R) (p : g.fits e)
    (le : g.first k d s l≤e.stop k d s) : g.first k d s l≤e.start k d s := by
  have lead := code_bounds (e.number d s) (Leg.data w o).2.1
  have endS := code_bounds (e.number d s) (Leg.data w o).2.2
  have f : border k d l 0≤g.first k d s l ∧ g.first k d s l<border k d l 1 :=
    beacon_ok (w.place (g.inc _)) _ _ _
  have large := Nat.lt_of_lt_of_le f.2 (border_le k d l w.1)
  rw [border_end] at large
  have small := f.1
  rw [border,Nat.zero_mul] at small
  by_cases lt : e.number d s<l
  · have high : e.stop k d s ≤ l*(k*d) :=
      Nat.le_trans endS.2 (Nat.mul_le_mul_right _ lt)
    omega
  by_cases gt : l<e.number d s
  · have low : (l+1)*(k*d)<e.start k d s :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ gt) lead.1
    omega
  rw [Pattern.start w o p,show e.number d s=l by omega]
  unfold Pattern.first beacon block
  have := Nat.zero_le (oriented k l e.first*d)
  omega

theorem beacon_inj (xD : x<d) (yD : y<d) (ik : i<k) (jk : j<k)
    (eq : beacon k d l x i=beacon k d r y j) : l=r ∧ i=j := by
  have ex := orient_bound l xD
  have ey := orient_bound r yD
  have a := bgrow ik ex
  have c := bgrow jk ey
  have e := Nat.succ.inj eq
  change block (k*d) l (block d i (oriented d l x))=block (k*d) r (block d j (oriented d r y)) at e
  have u := congrArg (fun z => z/(k*d)) e
  have v := congrArg (fun z => z%(k*d)/d) e
  simp only [bdiv a,bdiv c] at u
  simp only [bmod a,bmod c,bdiv ex,bdiv ey] at v
  exact ⟨u,v⟩

theorem Pattern.stop_data (w : FitsWidth k d R s) (o : e.on k R) (p : g.fits e)
    (ik : i<k) (eq : e.stop k d s=g.dest k d s l i) :
    e.index=l/4 ∧ e.role=sign l ∧ e.last=oriented k l i := by
  rw [Pattern.stop w o p] at eq
  obtain ⟨z,h⟩ := beacon_inj (w.place (g.out _)) (w.place (g.out _))
    (orient_bound _ o.2.2.2.2.1) ik eq
  subst l
  have id := e.ident o.2.1 d s
  exact ⟨id.1.symm,id.2.1.symm,by rw [←h,SharedGrid.reflect _ o.2.2.2.2.1]⟩

theorem strict_lane (w : FitsWidth k d R s) (o : e.on k R) (ij : i<j) (jk : j<k)
    (r : e.index=l/4) (t : e.role=sign l)
    (x : e.first=oriented k l i) (y : e.last=oriented k l j) :
    e.number d s=l := by
  have h := w.place o.2.2.2.2.2.1
  have u := w.place o.2.2.2.2.2.2
  by_cases pos : l%2=0
  · rw [oriented,if_pos pos] at x y
    have lt : e.inlet d s<e.endpt d s := bsep (by omega) h _
    rw [Leg.number,if_pos (Nat.le_of_lt lt),r,t,sign];omega
  rw [oriented,if_neg pos] at x y
  have lt : e.endpt d s<e.inlet d s := bsep (by omega) u _
  rw [Leg.number,if_neg (Nat.not_le.mpr lt),r,t,sign];omega

#print axioms Pattern.stop_data
#print axioms strict_lane
end Rated
