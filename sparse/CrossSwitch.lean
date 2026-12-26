-- 换线只按时段编号递增时收费，时段末可换到一个不承担发车的最终布局。
import sparse.CrossDocks
namespace Rated.Mixed.Trip.Packing
open SlideCore SharedGrid SharedLine.Spot TimedDrain RatedLine
open SharedLine (total total_change total_mono total_const)
variable {k b R s d i j t r u v x y l a c n N P : Nat}
    {w : Trip k R N P} {q : Mesh k b R s} (p : Packing w n b s q)

def unitSwap (k b n N : Nat) :=
  4000000*(2*((N+1)*8+(thinSize k b+thinSize k b)*(b+4))+n*n)
def switches (w : Trip k R N P) (b n j : Nat) :=
  if w.time j=w.time (j+1) then 0 else unitSwap k b n N

theorem total_switch (w : Trip k R N P) (b n : Nat) :
    total N (switches w b n) ≤ P*unitSwap k b n N := by
  have run (t) (ht : t≤N) : total t (switches w b n) ≤ w.time t*unitSwap k b n N := by
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      have active := ih (by omega)
      have sorted := w.up _ ht
      rw [total,switches]
      split
      · rename_i eq
        rw [←eq,Nat.add_zero];exact active
      have z := Nat.mul_le_mul_right (unitSwap k b n N) (show w.time t+1≤w.time (t+1) by omega)
      rw [Nat.succ_mul] at z
      omega
  exact Nat.le_trans (run _ (Nat.le_refl _)) (Nat.mul_le_mul_right _ w.last)

theorem switch (hj : j<N) :
    change n N (thinSize k b) (thinSize k b) (j+1) (p.current j) (p.current (j+1))
      (switches w b n j) := by
  unfold switches
  split
  · rename_i eq
    rw [current,current,eq]
    exact Or.inl ⟨rfl,rfl,rfl⟩
  have pair := q.pair p.fits (show inside k (0,0) from ⟨q.rows,q.rows⟩)
    (show inside R (0,0) from ⟨q.residues,q.residues⟩) (Nat.le_refl _)
  obtain ⟨x,y,hx,hy,ne,nx,ny,_⟩ := pair
  have d := field_cost p.slots (w.plot q (w.time j)) (w.plot q (w.time (j+1))) n
  exact (p.frame _).switch (p.frame _) hj hx hy nx ny ne
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left 2 d) _))

theorem schedule :
    Schedule n N (thinSize k b) (thinSize k b) (clearSquare k b R s)
      (plain (w.Xh b s)) (w.Dh b s) (plain (w.Xv b s)) (w.Dv b s)
      p.current (switches w b n) := by
  refine ⟨q.large p.fits,?_,fun _ e => p.working e,fun _ e => p.switch e⟩
  rw [p.began]
  have := q.large p.fits
  simp only [inside,corner];omega

theorem hCount :
    total N (cross_h N p.current (plain (w.Xh b s)) (w.Dh b s))≤N*(4*k) := by
  rw [←total_const]
  apply total_mono
  intro j hj
  exact (p.rows (w.time (rev N j))).cross (w.horiz q) hj

theorem vCount :
    total N (cross_v p.current (plain (w.Xv b s)) (w.Dv b s))≤N*(4*k) := by
  rw [←total_const]
  apply total_mono
  exact fun j hj => (p.cols (w.time j)).cross (w.vert q) hj

#print axioms schedule
#print axioms vCount
end Rated.Mixed.Trip.Packing


