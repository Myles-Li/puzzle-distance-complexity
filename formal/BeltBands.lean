-- SPDX-License-Identifier: MIT
import BeltTravel

/-! 不同三行带只在第一列经过。保护旧带的槽位，并保留未来带的初始条件。 -/
open ClearRows OptimalSearch Parking
namespace Belt
variable {T : Type} {d : Data T} {x y z : Box T} {a r j v : Int}
  {q m k t p : Nat}

theorem leave_fixed (d : Data T) (x : Box T) (q : Nat)
    (nr : r ≠ a) (nj : j ≠ 1) {i : T} (e : x.1 i=(r,j)) :
    (leave d x a q).1 i = (r,j) := by
  have h : (across x a (-1) (d.L+q) 1).1 i = (r,j) := by
    simp [across,e,push,nr]
  unfold leave
  rw [down_fixed _ _ _ i (by rw [h]; exact nj),h]

theorem band_fixed (R : Range d a q) (nj : j ≠ 1) (nr : r<a-1 ∨ a+1<r)
    {i : T} (e : x.1 i=(r,j)) : (band d x a q k).1 i=(r,j) := by
  apply leave_fixed d _ _ (by omega) nj
  have order : Order d.L d.R (code d.L q k) := by rw [R.span]; exact code_order _ _ _
  have f : (entry d x a).1 i=(r,j) := by
    simp [entry,across,e,push,show r≠a by omega]
  unfold archiveEnd
  simp only [finish,f]
  exact tours_other order (by omega) (by omega) (by omega)

def Stack (d : Data T) (x : Box T) (a : Int) (q p : Nat) :=
  ∀ i : Nat, i<p → Range d (a+3*i) q ∧ Ready d (a+3*i) d.L d.R x

theorem Stack.here (f : Stack d x a q (p+1)) :
    Range d a q ∧ Ready d a d.L d.R x := by simpa using f 0 (by omega)

theorem ready_preserved (lane : Range d a q) (ok : Solid d.n x) (oy : Solid d.n y)
    (h : x.2.2 = 1) (ready : Ready d a d.L d.R x)
    (fixed : ∀ i r j, a-1≤r → r≤a+1 → 1<j → x.1 i=(r,j) → y.1 i=(r,j)) :
    Ready d a d.L d.R y := by
  intro i
  have keep := ready i
  intro left right
  by_cases own : a-1 ≤ (y.1 i).1 ∧ (y.1 i).1 ≤ a+1
  · have en := lane.start
    have neq : x.2 ≠ y.1 i := by
      intro eq
      rw [eq] at h
      omega
    have eq := from_fixed ok oy neq
      (fun t => fixed t (y.1 i).1 (y.1 i).2 own.1 own.2 (by omega)) (i:=i) rfl
    rw [eq] at keep
    exact keep left right
  · omega

theorem Stack.later (f : Stack d x a q (p+1)) (ok : Solid d.n x) (blank : x.2=(a,1)) :
    Stack d (band d x a q k) (a+3) q p := by
  intro j hj
  obtain ⟨L,G⟩ := f (j+1) (by omega)
  rw [show a+3*(↑(j+1):Int)=a+3+3*(j:Int) by omega] at L G
  obtain ⟨R,F⟩ := f.here
  have paid := band_paid (k:=k) R ok blank F
  refine ⟨L,ready_preserved L ok paid.solid (by rw [blank]) G ?_⟩
  intro i r v lo hi far
  exact band_fixed R (by omega) (by omega)

def ride (d : Data T) (x : Box T) (a : Int) (q : Nat) : Nat → Nat → Box T
  | 0,_ => x
  | p+1,k =>
    ride d (band d x a q (k % fact q)) (a+3) q p (k / fact q)

theorem ride_paid (f : Stack d x a q p) (ok : Solid d.n x) (blank : x.2=(a,1)) :
    Paid d x (ride d x a q p k) (p*limit d.n q) (p*loss d.n q) (2*p) := by
  induction p generalizing a x k with
  | zero => simp only [ride,Nat.zero_mul,Nat.mul_zero]; exact stay d ok
  | succ p ih =>
    rw [ride,Nat.succ_mul p,Nat.succ_mul p]
    obtain ⟨r,g⟩ := f.here
    have b := band_paid (k:=k%fact q) r ok blank g
    have rest := ih (k:=k/fact q) (f.later ok blank) b.solid (band_blank _ _ _ _ _)
    exact (b.trans rest).widen (by omega) (by omega) (by omega)

theorem ride_fixed (f : Stack d x a q p) (ok : Solid d.n x) (blank : x.2=(a,1))
    (nj : j ≠ 1) (nr : r<a-1)
    {i : T} (e : x.1 i=(r,j)) : (ride d x a q p k).1 i=(r,j) := by
  induction p generalizing a x k with
  | zero => exact e
  | succ p ih =>
    rw [ride]
    obtain ⟨R,g⟩ := f.here
    have b := band_paid (k:=k%fact q) R ok blank g
    exact ih (f.later ok blank) b.solid (band_blank _ _ _ _ _) (by omega)
      (band_fixed R nj (.inl nr) e)

theorem after_archive (f : Stack d x a q (p+1)) (ok : Solid d.n x) (blank : x.2=(a,1))
    (nj : 1 < j) {i : T} (e : (archiveEnd d x a q (k%fact q)).1 i = (a-1,j)) :
    (ride d x a q (p+1) k).1 i = (a-1,j) := by
  obtain ⟨R,g⟩ := f.here
  have b := band_paid (k:=k%fact q) R ok blank g
  rw [ride]
  exact ride_fixed (f.later ok blank) b.solid (band_blank _ _ _ _ _)
    (by omega) (by omega) (leave_fixed d _ q (by omega) (by omega) e)

theorem read_archive (f : Stack d x a q (p+1)) (ok : Solid d.n x) (blank : x.2=(a,1))
    (nj : 1 < j) {i : T} (e : (ride d x a q (p+1) k).1 i = (a-1,j)) :
    (archiveEnd d x a q (k%fact q)).1 i = (a-1,j) := by
  obtain ⟨R,g⟩ := f.here
  have b := archive_paid (k:=k%fact q) R ok blank g
  have h := (ride_paid (k:=k) f ok blank).solid
  exact from_fixed b.solid h (by rw [archive_blank]; simp; omega)
    (fun _ => after_archive f ok blank nj) e

theorem ride_head (f : Stack d x a q (p+1)) (ok : Solid d.n x) (blank : x.2=(a,1))
    (eq : ride d x a q (p+1) k = ride d x a q (p+1) t) :
    k%fact q = t%fact q := by
  obtain ⟨R,g⟩ := f.here
  have seq : ∀ v, Order d.L d.R (code d.L q v) := by
    intro v
    rw [R.span]
    exact code_order _ _ _
  have ent := entry_paid R ok blank
  apply code_inj d.L q (Nat.mod_lt _ (fact_pos q)) (Nat.mod_lt _ (fact_pos q))
  apply Classical.byContradiction
  intro diff
  obtain ⟨i,v,pv,le,ne⟩ := inject_order (seq _) (seq _) (by rw [code_length,code_length])
    diff R.legal ent.solid rfl (entry_ready g)
  apply ne
  apply read_archive f ok blank pv
  rw [← eq]
  exact after_archive f ok blank pv le

theorem ride_inj (f : Stack d x a q p) (ok : Solid d.n x) (blank : x.2=(a,1))
    (kb : k < fact q ^ p) (tb : t < fact q ^ p)
    (eq : ride d x a q p k = ride d x a q p t) : k=t := by
  induction p generalizing a x k t with
  | zero => simp only [Nat.pow_zero] at kb tb; omega
  | succ p ih =>
    have h := ride_head f ok blank eq
    apply recover h
    rw [Nat.pow_succ,Nat.mul_comm] at kb tb
    rw [ride,ride,← h] at eq
    obtain ⟨R,g⟩ := f.here
    have b := band_paid (k:=k%fact q) R ok blank g
    exact ih (f.later ok blank) b.solid (band_blank _ _ _ _ _)
      (pieces (fact_pos q) kb) (pieces (fact_pos q) tb) eq

#print axioms ride_inj
end Belt

