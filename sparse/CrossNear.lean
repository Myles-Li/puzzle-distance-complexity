-- 同期站点落在压平后的参考格附近。换期时最远移动 b+4。
import sparse.CrossLeg
namespace Rated.Mixed
open SlideCore SharedGrid SharedLine.Spot TimedDrain
open SharedLine (total total_mono total_change total_const)
variable {k b n N D R s h J H P i j l t r x y a c d : Nat} {p f : Plane k b}
  {z : SlotPlan k b N} {u v : Bool} {X Y : Dest} {m : Map}

variable {w : Arc}

-- 直接按线号和沿线偏移写站点，供两端的近距估计使用。
noncomputable def location (p : Plane k b) (u : Bool) (l x : Nat) : Cell :=
  if horizontal u l then (startRow p.h (l/4) (l%4),place p.v x)
  else (place p.h x,startRow p.v (l/4) (l%4))

theorem row_dist (p : Plane k b) (i j : Nat) (ht : t<4) (c : Nat) (xD : x<b-4) :
    dist (block b i (c*s),block b j x)
      (block b i (peg s c t),place p.v (block (b-4) j x))≤24 := by
  rw [p.v.here _ xD]
  have a := (Rated.rows p.v j).near x
  simp only [dist,block,peg];omega

theorem point_code (p : Plane k b) (u : Bool) (l : Nat) (xD : x<k*(b-4)) :
    point p u (code (k*(b-4)) l x)=location p u l x := by
  simp only [point,location,lane_code _ xD,offset_code _ xD]

theorem initial_near (e : w.valid k R) (f : Pin R) (q : Mesh k b R s) :
    dist (w.U f k b s) (point (f.plot q) true ((w.initial f k).stop k (b-4) s))≤24 ∧
    dist (w.E f k b s) (point (f.plot q) true ((w.initial f k).start k (b-4) s))≤24 := by
  obtain ⟨l,_,t,lo,hi⟩ := same_start q.narrow (Arc.initial_ok e f)
  rw [Leg.stop,Leg.start,point_code _ _ _ hi,point_code _ _ _ lo]
  simp only [location,initial_side e,l,Arc.U,Arc.E,base,stamp,cornerAt]
  have a := e.2.2.2.1
  by_cases r : w.role=0
  · simp only [decide_eq_true r,if_true,Arc.initial,Arc.elbow,Arc.left,if_pos r,
      Leg.endpt,Leg.inlet,startRow,Pin.plot,edgeAxis] at t ⊢
    exact ⟨row_dist (f.plot q) _ _ t _ (q.narrow.place (squash_lt _ _ a)),
      row_dist (f.plot q) _ _ t _ (q.narrow.place (squash_lt _ _ f.good.2))⟩
  simp only [decide_eq_false r,Bool.false_eq_true,if_false,Arc.initial,Arc.elbow,Arc.left,if_neg r,
    Leg.endpt,Leg.inlet,startRow,Pin.plot,edgeAxis] at t ⊢
  exact ⟨Rated.col_dist (f.plot q) _ _ t _ (q.narrow.place (squash_lt _ _ a)),
    Rated.col_dist (f.plot q) _ _ t _ (q.narrow.place (squash_lt _ _ f.good.1))⟩

theorem final_near (e : w.valid k R) (f : Pin R) (q : Mesh k b R s) :
    dist (w.T f k b s) (point (f.plot q) false ((w.final f k).stop k (b-4) s))≤24 ∧
    dist (w.E f k b s) (point (f.plot q) false ((w.final f k).start k (b-4) s))≤24 := by
  obtain ⟨l,_,t,lo,hi⟩ := same_start q.narrow (Arc.final_ok e f)
  rw [Leg.stop,Leg.start,point_code _ _ _ hi,point_code _ _ _ lo]
  simp only [location,final_side e,l,Arc.T,Arc.E,base,stamp,cornerAt]
  have a := e.2.2.2.2
  by_cases r : w.role=0
  · simp only [decide_eq_false (show ¬w.role≠0 by omega),Bool.false_eq_true,if_false,Arc.final,
      Arc.elbow,Arc.right,if_pos r,Leg.endpt,Leg.inlet,startRow,Pin.plot,edgeAxis] at t ⊢
    exact ⟨Rated.col_dist (f.plot q) _ _ t _ (q.narrow.place (squash_lt _ _ a)),
      Rated.col_dist (f.plot q) _ _ t _ (q.narrow.place (squash_lt _ _ f.good.1))⟩
  simp only [decide_eq_true (show w.role≠0 from r),if_true,Arc.final,Arc.elbow,Arc.right,if_neg r,
    Leg.endpt,Leg.inlet,startRow,Pin.plot,edgeAxis] at t ⊢
  exact ⟨row_dist (f.plot q) _ _ t _ (q.narrow.place (squash_lt _ _ a)),
    row_dist (f.plot q) _ _ t _ (q.narrow.place (squash_lt _ _ f.good.2))⟩

#print axioms initial_near
#print axioms final_near
end Rated.Mixed

