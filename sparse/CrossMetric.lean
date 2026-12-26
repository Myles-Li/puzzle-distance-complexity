-- 两方向均沿删除交点后的线移动，转置后用同一相邻断点估计。
import sparse.CrossField
namespace Rated.Mixed
open SlideCore SharedGrid SharedLine.Spot TimedDrain
open SharedLine (total total_mono total_change total_const)
variable {k b n N D R s h J H P i j l t r x y a c d : Nat} {p f : Plane k b}
  {z : SlotPlan k b N} {u v : Bool} {X Y : Dest} {m : Map}

def Curve (p : Plane k b) (u : Bool) (m : Map) :=
  ∀ i, 0<i → i≤thinSize k b → m (wire i)=point p u i

def travel (p : Plane k b) (u : Bool) (l : Nat) := if horizontal u l then p.v else p.h

theorem Curve.metric (q : Curve p u m) (li : 0<i) (hi : i≤thinSize k b)
    (lj : 0<j) (hj : j≤thinSize k b) (eq : lane (k*(b-4)) i=lane (k*(b-4)) j) :
    let a := travel p u (lane (k*(b-4)) i)
    dist (m (wire i)) (m (wire j))=
      norm (place a (offset (k*(b-4)) i)) (place a (offset (k*(b-4)) j)) := by
  rw [q i li hi,q j lj hj]
  simp only [point,travel,eq]
  split <;> simp only [dist,norm] <;> omega

theorem Curve.reach (q : Curve p u m) (pos : 0<k*(b-4)) : Reach (k*(b-4)) (4*k) m := by
  refine ⟨?_⟩
  intro i j li hi lj hj eq
  rw [q.metric li hi lj hj eq]
  have z := within_lane i j eq pos li lj
  let a := travel p u (lane (k*(b-4)) i)
  unfold norm
  rcases Nat.le_total (offset (k*(b-4)) i) (offset (k*(b-4)) j) with e|e <;>
    have := a.stretch e <;> dsimp only [a] at * <;>omega

theorem across (l : Mesh k b R s) (bound : k*b<n)
    (tx : traces k b R s x) (ty : traces k b R s (y+1)) :
    SlideNet.Aux n (clearSquare k b R s) (x,y) (x,y+2) 10 := by
  obtain ⟨_,_,uv,nu,nv⟩ := l.hold bound tx ty
  have i := (l.trace tx).1
  have j := (l.trace ty).1
  refine ⟨(x,y),5,5,_,_,?_,by decide,?_,?_,?_,?_,nu,nv,uv⟩ <;>
    simp only [fits,within] <;>omega

theorem Curve.skipped (q : Curve f u m) (l : Mesh k b R s) (bound : k*b<n) (cv : Covered R s f)
    (pos : 0<k*(b-4)) (li : 0<i) (hi : i+1≤thinSize k b)
    (eq : lane (k*(b-4)) i=lane (k*(b-4)) (i+1))
    (odd : dist (m (wire (i+1))) (m (wire i)) ≠ 1) :
    SlideNet.Aux n (clearSquare k b R s) (m (wire (i+1))) (m (wire i)) 10 := by
  have part (x y : Nat) (xD : x<k*(b-4)) (yh : y<4*k)
      (bad : dist (place f.h x,startRow f.v (y/4) (y%4))
        (place f.h (x+1),startRow f.v (y/4) (y%4)) ≠ 1) :
      SlideNet.Aux n (clearSquare k b R s) (place f.h x,startRow f.v (y/4) (y%4))
        (place f.h (x+1),startRow f.v (y/4) (y%4)) 10 := by
    rcases f.h.step x with z|⟨z,t,t4,on⟩
    · simp only [dist,z] at bad;omega
    rw [z]
    apply l.jump bound _ (cv.2.trace (by omega) (by omega))
    rw [←on]
    exact cv.1.trace ((Nat.div_lt_iff_lt_mul f.h.positive).mpr xD) t4
  have other (x y : Nat) (xD : x<k*(b-4)) (yh : y<4*k)
      (bad : dist (startRow f.h (y/4) (y%4),place f.v x)
        (startRow f.h (y/4) (y%4),place f.v (x+1)) ≠ 1) :
      SlideNet.Aux n (clearSquare k b R s) (startRow f.h (y/4) (y%4),place f.v x)
        (startRow f.h (y/4) (y%4),place f.v (x+1)) 10 := by
    rcases f.v.step x with z|⟨z,t,t4,on⟩
    · simp only [dist,z] at bad;omega
    rw [z]
    apply across l bound (cv.1.trace (by omega) (by omega))
    rw [←on]
    exact cv.2.trace ((Nat.div_lt_iff_lt_mul f.v.positive).mpr xD) t4
  rw [q (i+1) (by omega) hi,q i li (by omega)] at odd ⊢
  simp only [point,eq] at odd ⊢
  have cur := lane_weak (l:=4*k) pos hi (by omega)
  have h := within_lane i (i+1) eq pos li (by omega)
  have v : offset (k*(b-4)) (i+1)=offset (k*(b-4)) i+1 ∨
    offset (k*(b-4)) i=offset (k*(b-4)) (i+1)+1 := by omega
  by_cases e : horizontal u (lane (k*(b-4)) (i+1))=true
  · simp only [if_pos e] at odd ⊢
    rcases v with z|z
    · rw [z,dist_symm] at odd
      rw [z]
      exact reverse_aux (other _ _ (offset_lt pos i) cur odd)
    rw [z] at odd ⊢
    exact other _ _ (offset_lt pos _) cur odd
  simp only [if_neg e] at odd ⊢
  rcases v with z|z
  · rw [z,dist_symm] at odd
    rw [z]
    exact reverse_aux (part _ _ (offset_lt pos i) cur odd)
  rw [z] at odd ⊢
  exact part _ _ (offset_lt pos _) cur odd

#print axioms Curve.skipped
#print axioms Curve.reach
end Rated.Mixed

