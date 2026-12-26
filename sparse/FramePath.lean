-- 实体横、竖线上的同线距离与过线跳跃。
import sparse.FrameFinish
import sparse.CrossAux
namespace Rated
open SlideCore SharedGrid SharedLine.Spot TimedDrain
open SharedLine (Barrier Banded Spot coord)
variable {D n M N i x y z j l a c d0 u t P k b H h J cap sup R s : Nat}
    {X d stamp exc : Dest} {p : Spot} {m : Map} {f : Plane k b}

noncomputable def rowPoint (f : Plane k b) (i : Nat) :=
  (startRow f.h (lane (k*b) i/4) (lane (k*b) i%4),offset (k*b) i)
noncomputable def colPoint (f : Plane k b) (i : Nat) :=
  (place f.h (offset (k*(b-4)) i),
    startRow f.v (lane (k*(b-4)) i/4) (lane (k*(b-4)) i%4))

theorem lane_vec (D i : Nat) :
    laneCell D i=(lane D i/4,lane D i%4,offset D i) := by
  unfold laneCell offset course oriented lane
  dsimp only
  rw [show (i-1)/D%4%2=(i-1)/D%2 by omega]

theorem row_vector (f : Plane k b) (i : Nat) :
    f.atCell (horAddr k b i)=rowPoint f i := by rw [horAddr,lane_vec];rfl
theorem col_vector (f : Plane k b) (i : Nat) :
    f.atCell (verAddr k b i)=colPoint f i := by rw [verAddr,lane_vec];rfl

theorem row_value (f : Plane k b) (lo : x<k*b) (l : Nat) :
    rowPoint f (code (k*b) l x)=(startRow f.h (l/4) (l%4),x) := by
  rw [rowPoint,lane_code _ lo,offset_code _ lo]

theorem col_value (f : Plane k b) (lo : x<k*(b-4)) (l : Nat) :
    colPoint f (code (k*(b-4)) l x)=(place f.h x,startRow f.v (l/4) (l%4)) := by
  rw [colPoint,lane_code _ lo,offset_code _ lo]

def HCurve (f : Plane k b) (m : Map) :=
  ∀ i, 0<i → i≤full k b → m (wire i)=rowPoint f i
def VCurve (f : Plane k b) (m : Map) :=
  ∀ i, 0<i → i≤thinSize k b → m (wire i)=colPoint f i

theorem SlotPlan.horizontal (q : SlotPlan k b N) (f : Plane k b) :
    HCurve f (fun i => q.draw f n (hIx N i)) := by
  intro i lo hi
  dsimp only [hIx]
  rw [q.row f lo hi,row_vector]

theorem SlotPlan.vertical (q : SlotPlan k b N) (f : Plane k b) :
    VCurve f (fun i => q.draw f n (vIx N (full k b) i)) := by
  intro i lo _
  dsimp only [vIx]
  rw [q.col f lo,col_vector]

theorem HCurve.metric (q : HCurve f m) (pos : 0<k*b) (li : 0<i) (hi : i≤full k b)
    (lj : 0<j) (hj : j≤full k b) (eq : lane (k*b) i=lane (k*b) j) :
    dist (m (wire i)) (m (wire j))=norm i j := by
  rw [q i li hi,q j lj hj]
  have z := within_lane i j eq pos li lj
  simp only [rowPoint,dist,eq,norm];omega

theorem HCurve.reach (q : HCurve f m) (pos : 0<k*b) : Reach (k*b) (4*k) m := by
  refine ⟨?_⟩
  intro i j li hi lj hj eq
  rw [q.metric pos li hi lj hj eq,norm]
  omega

theorem VCurve.reach (q : VCurve f m) (pos : 0<k*(b-4)) : Reach (k*(b-4)) (4*k) m := by
  refine ⟨?_⟩
  intro i j li hi lj hj eq
  rw [q i li hi,q j lj hj]
  have z := within_lane i j eq pos li lj
  simp only [colPoint,dist,eq]
  rcases Nat.le_total (offset (k*(b-4)) i) (offset (k*(b-4)) j) with p|p <;>
    have := f.h.stretch p <;>omega

theorem VCurve.skipped (q : VCurve f m) (l : Mesh k b R s) (bound : k*b<n) (cv : Covered R s f)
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
  rw [q (i+1) (by omega) hi,q i li (by omega)] at odd ⊢
  simp only [colPoint,eq] at odd ⊢
  have cur := lane_weak (l:=4*k) pos hi (by omega)
  have h := within_lane i (i+1) eq pos li (by omega)
  have v : offset (k*(b-4)) (i+1)=offset (k*(b-4)) i+1 ∨
    offset (k*(b-4)) i=offset (k*(b-4)) (i+1)+1 := by omega
  rcases v with z|z
  · rw [z,dist_symm] at odd
    rw [z]
    exact reverse_aux (part _ _ (offset_lt pos i) cur odd)
  rw [z] at odd ⊢
  exact part _ _ (offset_lt pos _) cur odd

#print axioms VCurve.skipped
end Rated
