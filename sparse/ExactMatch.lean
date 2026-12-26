-- 把任意两组等长位置清单补为全盘置换。无需安全格、分箱或预留行。
import sparse.ExactJump
namespace ExactShift
open SlideCore SlideCore.Finishing Freight SharedLine Lane
abbrev Points := Nat → Cell
variable {n N M i j : Nat} {F G f g : Points} {x p : Cell} {A : Board}

def cost (N : Nat) (f g : Points) := total N (fun i => dist (f i) (g i))

structure Good (n N : Nat) (f : Points) : Prop where
  valid : ∀ i, i<N → inside n (f i)
  inj : Sep N f

theorem Good.extend (u : Good n N f) (hx : inside n x) (no : ¬Covers N f x) :
    Good n (N+1) (push N f x) := ⟨push_all u.valid hx,push_sep u.inj no⟩

theorem Good.full (u : Good n (n*n) F) (hx : inside n x) : Covers (n*n) F x :=
  Freight.full u.inj u.valid (Nat.le_refl _) hx

theorem extend_list (u : Good n N f) :
    ∃ F, Good n (n*n) F ∧ ∀ i, i<N → F i=f i := by
  have le := bounded u.inj u.valid
  generalize h : n*n-N=m
  induction m generalizing N f with
  | zero =>
    have eq : N=n*n := by omega
    subst N;exact ⟨f,u,fun _ _ => rfl⟩
  | succ m ih =>
    obtain ⟨x,hx,no⟩ := Freight.fresh (show N<n*n by omega) f
    obtain ⟨F,v,old⟩ := ih (u.extend hx no) (by omega) (by omega)
    exact ⟨F,v,fun i hi => (old i (by omega)).trans (push_old hi)⟩

theorem fill_cost (w : Good n M F) (v : Good n M G) (le : N≤M)
    (old : ∀ i, i<N → F i=f i) (og : ∀ i, i<N → G i=g i) :
    cost M F G ≤ cost N f g + 2*n*(M-N) := by
  induction M with
  | zero =>
    simp [cost,total]
  | succ M ih =>
    by_cases eq : N=M+1
    · subst N
      have z : cost (M+1) F G = cost (M+1) f g := by
        apply total_change
        intro i hi
        rw [old i hi,og i hi]
      rw [z]; exact Nat.le_add_right _ _
    have trunc {F : Points} (u : Good n (M+1) F) : Good n M F :=
      ⟨fun i hi => u.valid _ (by omega),fun i j hi hj => u.inj _ _ (by omega) (by omega)⟩
    have h := ih (trunc w) (trunc v) (by omega)
    have high := dist_cap (w.valid M (by omega)) (v.valid M (by omega))
    rw [show cost (M+1) F G = cost M F G + dist (F M) (G M) from rfl,
      show M+1-N=M-N+1 by omega,Nat.mul_succ]
    omega

theorem arrange (w : Good n (n*n) F) (v : Good n (n*n) G) :
    ∃ A, Regular n A ∧ (∀ i, i<n*n → A (F i)=G i) ∧
      ∀ p, md n A p ≤ cost (n*n) F G := by
  let _ : ∀ y, Decidable (Covers (n*n) F y) := fun _ => Classical.propDecidable _
  let A : Board := fun y => if h : Covers (n*n) F y then G (Classical.choose h) else y
  have atF (i) (hi : i<n*n) : A (F i) = G i := by
    have hit : Covers (n*n) F (F i) := ⟨i,hi,rfl⟩
    dsimp only [A]
    rw [dif_pos hit, w.inj _ i (Classical.choose_spec hit).1 hi (Classical.choose_spec hit).2]
  have closed : Closed n A := by
    intro y notfixed
    by_cases hit : Covers (n*n) F y
    · obtain ⟨i,hi,rfl⟩ := hit
      exact w.valid _ hi
    · exact False.elim (notfixed (by simp [A,hit]))
  have valid (y) (hy : inside n y) : inside n (A y) := by
    obtain ⟨i,hi,rfl⟩ := w.full hy
    rw [atF _ hi];exact v.valid _ hi
  have iff (y) : inside n (A y) ↔ inside n y := by
    refine ⟨fun h => ?_,valid y⟩
    by_cases eq : A y=y
    · rw [eq] at h;exact h
    · exact closed _ eq
  have inj : Inj A := by
    intro y z eq
    by_cases hy : inside n y
    · have hz := (iff z).mp (eq ▸ valid y hy)
      obtain ⟨i,hi,rfl⟩ := w.full hy
      obtain ⟨j,hj,rfl⟩ := w.full hz
      rw [atF _ hi,atF _ hj] at eq
      exact congrArg F (v.inj _ _ hi hj eq)
    · have hz : ¬inside n z := fun h => hy ((iff y).mp (eq.symm ▸ valid z h))
      have fy : A y=y := Classical.byContradiction (fun h => hy (closed _ h))
      have fz : A z=z := Classical.byContradiction (fun h => hz (closed _ h))
      exact fy.symm.trans (eq.trans fz)
  have board : IsBoard n A := by
    refine ⟨valid,fun _ _ _ _ e => inj e,?_⟩
    intro y hy
    obtain ⟨i,hi,rfl⟩ := v.full hy
    exact ⟨F i,w.valid i hi,atF i hi⟩
  refine ⟨A,⟨inj,closed,board⟩,atF,?_⟩
  intro p
  have a := inc_total (square_sep n) (g:=F)
    (fun _ hi => w.full (square_inside hi)) (fun z => if z=p then 0 else dist z (A z))
  refine Nat.le_trans a ?_
  apply total_mono
  intro i hi
  rw [atF i hi]
  split <;> omega

theorem complete (w : Good n N f) (v : Good n N g) (hp : inside n p)
    (nf : ¬Covers N f p) (ng : ¬Covers N g p) :
    ∃ A, Regular n A ∧ A p=p ∧ (∀ i, i<N → A (f i)=g i) ∧
      md n A p ≤ cost N f g + 2*n*(n*n-N) := by
  obtain ⟨F,Fok,fo⟩ := extend_list (w.extend hp nf)
  obtain ⟨G,Gok,go⟩ := extend_list (v.extend hp ng)
  obtain ⟨A,u,seq,high⟩ := arrange Fok Gok
  have le := bounded (w.extend hp nf).inj (w.extend hp nf).valid
  have fixed := seq N le
  rw [fo _ (by omega),go _ (by omega),push_here,push_here] at fixed
  have old (i) (hi : i<N) : F i=f i := (fo _ (by omega)).trans (push_old hi)
  have new (i) (hi : i<N) : G i=g i := (go _ (by omega)).trans (push_old hi)
  refine ⟨A,u,fixed,?_,Nat.le_trans (high p)
    (fill_cost Fok Gok (by omega : N≤n*n) old new)⟩
  intro i hi
  have h := seq i (by omega)
  rw [old i hi,new i hi] at h
  exact h

#print axioms complete
end ExactShift
