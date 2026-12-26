-- 将同一个局部槽清单复制到所有大箱。下标先每一圈扫过全部大箱，再切换微箱或序号。
import sparse.FramePool
namespace Rated
open SlideCore SharedGrid Freight
variable {k b R s Q d i j t a n N : Nat} {f : Nat → Nat}

def seats (k R Q : Nat) := Q*(R*R)*(k*k)
def Pool.chair (w : Pool d R s Q) (k i : Nat) :=
  let a := square k (i%(k*k))
  let u := w.get (i/(k*k))
  (block d a.1 u.1,block d a.2 u.2)

theorem Pool.chair_info (w : Pool d R s Q) (pk : 0<k) (hi : i<seats k R Q) :
    let z := w.chair k i
    inside (k*d) z ∧ (24≤z.1%d%s ∨ 24≤z.2%d%s) ∧
    (z.1%d,z.2%d)=w.get (i/(k*k)) ∧ block k (z.1/d) (z.2/d)=i%(k*k) := by
  have u := square_inside (Nat.mod_lt i (Nat.mul_pos pk pk))
  have z := (Nat.div_lt_iff_lt_mul (Nat.mul_pos pk pk)).mpr hi
  have a := w.valid.valid _ z
  have m := w.free _ z
  dsimp only [chair]
  refine ⟨⟨bgrow u.1 a.1,bgrow u.2 a.2⟩,?_⟩
  rw [bmod a.1,bmod a.2,bdiv a.1,bdiv a.2]
  exact ⟨m,rfl,bmake _ _⟩

theorem Pool.chairs (w : Pool d R s Q) (pk : 0<k) :
    ExactShift.Good (k*d) (seats k R Q) (w.chair k) := by
  refine ⟨fun _ h => (w.chair_info pk h).1,?_⟩
  intro i j hi hj eq
  have h := (w.chair_info pk hi).2.2
  have g := (w.chair_info pk hj).2.2
  rw [eq] at h
  have prod := Nat.mul_pos pk pk
  have same := w.valid.inj _ _ ((Nat.div_lt_iff_lt_mul prod).mpr hi)
    ((Nat.div_lt_iff_lt_mul prod).mpr hj) (h.1.symm.trans g.1)
  have e := bmake i (k*k)
  rw [same,h.2.symm.trans g.2,bmake] at e
  exact e.symm

def Assignment (N : Nat) (f : Nat → Nat) := (∀ i, i<N → f i<N) ∧ Sep N f
theorem naturalOrder (N : Nat) : Assignment N id := ⟨fun _ h => h,fun _ _ _ _ e => e⟩

def Pool.cells (w : Pool d R s Q) (k : Nat) (f : Nat → Nat) (i : Nat) : Cell :=
  if i=0 then (0,0) else w.chair k (f (i-1))

theorem Pool.nz (w : Pool d R s Q) (pk : 0<k) (hi : i<seats k R Q) :
    w.chair k i≠(0,0) := by
  intro eq
  have z := (w.chair_info pk hi).2.1
  simp only [eq,Nat.zero_mod] at z
  omega

def placed (q : Mesh k b R s) (w : Pool (b-4) R s Q) (u : Assignment (seats k R Q) f) :
    SlotPlan k b (seats k R Q) where
  cell := w.cells k f
  valid := by
    intro i hi
    unfold Pool.cells
    split
    · have h := Nat.mul_pos q.rows (show 0<b-4 by have := q.depth;omega)
      exact ⟨h,h⟩
    exact (w.chairs q.rows).valid _ (u.1 _ (by omega))
  one := by
    intro i j hi hj eq
    unfold Pool.cells at eq
    split at eq <;> split at eq
    · omega
    · exact False.elim (w.nz q.rows (u.1 _ (by omega)) eq.symm)
    · exact False.elim (w.nz q.rows (u.1 _ (by omega)) eq)
    have same := (w.chairs q.rows).inj _ _ (u.1 _ (by omega)) (u.1 _ (by omega)) eq
    have := u.2 _ _ (by omega) (by omega) same
    omega

theorem secured (q : Mesh k b R s) (w : Pool (b-4) R s Q) (u : Assignment (seats k R Q) f) :
    Secured s (placed q w u) := by
  intro i lo hi
  simp only [placed,Pool.cells,if_neg (by omega : i≠0)]
  exact (w.chair_info q.rows (u.1 _ (by omega))).2.1

noncomputable def chairMap (w : Pool (b-4) R s Q) (p : Plane k b) (i : Nat) :=
  let c := w.chair k i
  (place p.h c.1,place p.v c.2)

theorem draw_chair (q : Mesh k b R s) (w : Pool (b-4) R s Q) (u : Assignment (seats k R Q) f)
    (p : Plane k b) (hi : i<seats k R Q) :
    (placed q w u).draw p n (i+1)=chairMap w p (f i) := by
  rw [SlotPlan.ordinary _ _ (Nat.succ_pos _) hi]
  simp only [placed,Pool.cells,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,chairMap]
  rfl

theorem good_chairs (q : Mesh k b R s) (w : Pool (b-4) R s Q) (p : Plane k b) (bound : k*b<n) :
    ExactShift.Good n (seats k R Q) (chairMap w p) ∧
    ∀ i, i<seats k R Q → chairMap w p i ≠ SlideCore.corner n := by
  have z := (placed q w (naturalOrder _)).good p bound
  have lo (i) (hi : i<seats k R Q) : i+1<supportSize (seats k R Q) (full k b) (thinSize k b) := by
    unfold supportSize;omega
  have atIx (i) (hi : i<seats k R Q) :
      (placed q w (naturalOrder _)).draw p n (i+1)=chairMap w p i := draw_chair q w _ p hi
  refine ⟨⟨fun i hi => atIx i hi ▸ z.valid _ (lo _ hi),?_⟩,?_⟩
  · intro i j hi hj eq
    have := z.inj _ _ (lo _ hi) (lo _ hj) ((atIx i hi).trans (eq.trans (atIx j hj).symm))
    omega
  intro i hi eq
  have d := lo _ hi
  have := z.inj _ 0 d (by omega) ((atIx i hi).trans (eq.trans (SlotPlan.corner _ _ _).symm))
  omega

#print axioms secured
#print axioms good_chairs
end Rated
