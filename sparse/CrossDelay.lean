-- 每条压缩线跳过横向或竖向的 4k 个位置。用沿线的累计位移直接控制过线费用。
import sparse.CrossMetric
namespace Rated.Mixed
open SlideCore SharedGrid SharedLine.Spot TimedDrain
open SharedLine (total total_mono total_change total_const)
variable {k b n N D R s h J H P i j l t r x y a c d : Nat} {p f : Plane k b}
  {z : SlotPlan k b N} {u v : Bool} {X Y : Dest} {m : Map}

open SlideNet

theorem single_delay (a : Axis k b) (pos : 0<k*(b-4))
    (li : 0<i) (eq : lane (k*(b-4)) i=lane (k*(b-4)) (i+1)) :
    lag a i + (if norm (place a (offset (k*(b-4)) i))
        (place a (offset (k*(b-4)) (i+1)))=1 then 0 else 1) = lag a (i+1) := by
  have dir := towards pos li eq
  have v := a.delay (offset_lt pos i)
  have w := a.delay (offset_lt pos (i+1))
  simp only [norm,lag,←eq]
  split at dir
  · rename_i e
    have z := a.step (offset (k*(b-4)) i)
    rw [dir] at z
    rw [if_pos e,if_pos e]
    split <;>omega
  rename_i e
  have z := a.step (offset (k*(b-4)) (i+1))
  rw [dir] at z
  rw [if_neg e,if_neg e]
  split <;>omega

theorem Curve.delay (q : Curve p u m) (w : Fleets X Y N (4*k) (k*(b-4))) (h : j<N)
    (lo : X j≤i) (hi : i<Y j) :
    let a := travel p u (lane (k*(b-4)) (Y j))
    lag a i + gapCross (project m) (X j) i = lag a (i+1) := by
  obtain ⟨li,ii,eq⟩ := w.adjacent h lo hi
  have e := q.metric li (Nat.le_of_lt ii) (by omega : 0<i+1) ii eq
  dsimp only at e
  rw [dist_symm] at e
  rw [w.span h lo (Nat.le_of_lt hi)] at e
  simp only [gapCross,if_neg (Nat.not_lt.mpr lo),project,e]
  exact single_delay _ w.1 li eq

theorem Curve.cross (q : Curve p u m) (w : Fleets X Y N (4*k) (k*(b-4))) (h : j<N) :
    nCross (project m) (X j) (Y j)≤4*k := by
  let a := travel p u (lane (k*(b-4)) (Y j))
  have sweep (t) (lo : X j≤t) (hi : t≤Y j) :
      lag a (X j) + nCross (project m) (X j) t=lag a t := by
    induction t with
    | zero =>
      have e : 0<X j := (w.2.1 _ h).1
      omega
    | succ t ih =>
      by_cases e : X j=t+1
      · rw [e,no_cross_yet,Nat.add_zero]
      have first := ih (by omega) (by omega)
      have last := q.delay w h (by omega : X j≤t) hi
      unfold nCross at *
      rw [total,←Nat.add_assoc,first,last]
  have v := sweep _ (w.2.1 j h).2.1 (Nat.le_refl _)
  have bound := lag_bound a w.1 (Y j)
  omega

#print axioms Curve.cross
end Rated.Mixed

