-- 一条实线最多跨过 4k 个不同横线交点。用随方向变换的累计读数，避免端点重复求和。
import sparse.FramePath
namespace Rated
open SlideCore SharedGrid SharedLine.Spot TimedDrain SlideNet
open SharedLine (total total_mono zero_total)
variable {D n M N i x y z j l a c d0 u t P k b H h J cap sup R s : Nat}
    {X d stamp exc : Dest} {m : Map} {f : Plane k b}

theorem Fleets.adjacent (w : Fleets X d N M D) (h : j<N) (lo : X j≤i) (hi : i<d j) :
    0<i ∧ i+1≤M*D ∧ lane D i=lane D (i+1) := by
  have p : 0<X j := (w.2.1 j h).1
  exact ⟨Nat.lt_of_lt_of_le p lo,Nat.le_trans hi (w.endValid h).2,
    (w.span h lo (Nat.le_of_lt hi)).trans (w.span h (by omega : X j≤i+1) hi).symm⟩

theorem HCurve.adjacent (q : HCurve f m) (w : Fleets X d N (4*k) (k*b)) (h : j<N)
    (lo : X j≤i) (hi : i<d j) : dist (m (wire (i+1))) (m (wire i))=1 := by
  obtain ⟨li,ii,eq⟩ := w.adjacent h lo hi
  rw [q.metric w.1 (by omega) ii li (by omega : i≤4*k*(k*b)) eq.symm,norm];omega

theorem HCurve.cross (q : HCurve f m) (w : Fleets X d N (4*k) (k*b)) (h : j<N) :
    nCross (project m) (X j) (d j) = 0 := by
  refine Eq.trans (SharedLine.total_change _ ?_) (zero_total _)
  intro i hi
  unfold gapCross
  split
  · rfl
  rw [project,project,if_pos (q.adjacent w h (by omega) hi)]

theorem Axis.delay (q : Axis k b) (ix : i<k*(b-4)) :
    i≤place q i ∧ place q i≤i+4*k := by
  have hi := (q.stretch (Nat.le_of_lt ix)).1
  have lo := (q.stretch (Nat.zero_le i)).1
  rw [q.endValue] at hi
  have w : k*(b-4)+k*4=k*b := by
    rw [←Nat.mul_add,Nat.sub_add_cancel (show 4≤b by have := q.size;omega)]
  omega

noncomputable def lag (q : Axis k b) (i : Nat) :=
  let u := offset (k*(b-4)) i
  if lane (k*(b-4)) i%2=0 then place q u-u else 4*k-(place q u-u)

theorem lag_bound (q : Axis k b) (pos : 0<k*(b-4)) (i : Nat) : lag q i≤4*k := by
  have a := q.delay (offset_lt pos i)
  unfold lag
  dsimp only
  split <;>omega

theorem towards (pos : 0<D) (li : 0<i) (e : lane D i=lane D (i+1)) :
    if lane D i%2=0 then offset D i+1=offset D (i+1) else offset D (i+1)+1=offset D i := by
  have u := code_offset pos li
  have v := code_offset pos (by omega : 0<i+1)
  have a := offset_lt pos i
  have b := offset_lt pos (i+1)
  rw [←e] at v
  unfold code block oriented at u v
  split <;> split at u <;>split at v <;>omega

theorem VCurve.lag (q : VCurve f m) (w : Fleets X d N (4*k) (k*(b-4))) (h : j<N)
    (lo : X j≤i) (hi : i<d j) :
    Rated.lag f.h i + gapCross (project m) (X j) i = Rated.lag f.h (i+1) := by
  obtain ⟨li,ii,eq⟩ := w.adjacent h lo hi
  have dir := towards w.1 li eq
  have a := f.h.delay (offset_lt w.1 i)
  have next := f.h.delay (offset_lt w.1 (i+1))
  have sp := f.h.step
  simp only [gapCross,if_neg (Nat.not_lt.mpr lo),project,q i li (by omega : i≤4*k*(k*(b-4))),
    q (i+1) (by omega) ii,colPoint,dist,Rated.lag,←eq]
  split at dir
  · rename_i e
    have z := sp (offset (k*(b-4)) i)
    rw [dir] at z
    rw [if_pos e,if_pos e]
    split <;>omega
  rename_i e
  have z := sp (offset (k*(b-4)) (i+1))
  rw [dir] at z
  rw [if_neg e,if_neg e]
  split <;>omega

theorem VCurve.cross (q : VCurve f m) (w : Fleets X d N (4*k) (k*(b-4))) (h : j<N) :
    nCross (project m) (X j) (d j)≤4*k := by
  have sweep (t) (lo : X j≤t) (hi : t≤d j) :
      Rated.lag f.h (X j) + nCross (project m) (X j) t=Rated.lag f.h t := by
    induction t with
    | zero =>
      have e : 0<X j := (w.2.1 _ h).1
      omega
    | succ t ih =>
      by_cases e : X j=t+1
      · rw [e,no_cross_yet,Nat.add_zero]
      have a := ih (by omega) (by omega)
      have b := q.lag w h (by omega : X j≤t) hi
      unfold nCross at *
      rw [total,←Nat.add_assoc,a,b]
  have v := sweep _ (w.2.1 j h).2.1 (Nat.le_refl _)
  have bound := lag_bound f.h w.1 (d j)
  omega

#print axioms HCurve.cross
#print axioms VCurve.cross
end Rated
