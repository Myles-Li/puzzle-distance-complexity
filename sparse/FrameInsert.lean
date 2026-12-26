-- 在固定整数坐标中插入若干不相邻的空行或空列。未预留的格保持相对次序，位移至多预留条数。
import sparse.FrameSlots
namespace Rated
open SharedLine (total total_mono total_add total_change total_const one_cell transpose)
variable {m k i j x y z : Nat}

structure Rails (m : Nat) where
  hit : Nat → Bool
  separate : ∀ i, hit i=true → hit (i+1)=false
  top : hit 0=false
  totalHits : ∀ i, total i (fun j => if hit j then 1 else 0)≤m

def plugged (r : Rails m) : Nat → Nat
  | 0 => 0
  | j+1 => let z := plugged r j + 1
           if r.hit z then z+1 else z

theorem Rail_step (r : Rails m) (i : Nat) :
    (r.hit (plugged r i+1)=false ∧ plugged r (i+1)=plugged r i+1) ∨
    (r.hit (plugged r i+1)=true ∧ plugged r (i+1)=plugged r i+2) := by
  cases e : r.hit (plugged r i+1) <;> simp [plugged,e]

theorem Rails.clear (r : Rails m) (i : Nat) : r.hit (plugged r i)=false := by
  cases i with
  | zero => exact r.top
  | succ i =>
    rcases Rail_step r i with ⟨none,eq⟩|⟨hit,eq⟩
    · rw [eq];exact none
    rw [eq]
    exact r.separate _ hit

theorem Rails.count (r : Rails m) (i : Nat) :
    plugged r i=i+total (plugged r i) (fun j => if r.hit j then 1 else 0) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rcases Rail_step r i with ⟨_,eq⟩|⟨hit,eq⟩
    · rw [eq,total,r.clear i];simp;omega
    rw [eq,total,total,r.clear i,hit];simp;omega

theorem Rails.near (r : Rails m) (i : Nat) :
    i≤plugged r i ∧ plugged r i≤i+m := by
  have x := r.count i
  have y := r.totalHits (plugged r i)
  omega

theorem Rails.order (r : Rails m) (lt : i<j) : plugged r i<plugged r j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have z := Rail_step r j
    by_cases eq : i=j
    · subst i;omega
    have q := ih (by omega);omega

theorem Rails.inject (r : Rails m) (eq : plugged r i=plugged r j) : i=j := by
  by_cases a : i<j
  · have := r.order a;omega
  by_cases b : j<i
  · have := r.order b;omega
  omega

theorem Rails.shifts (r : Rails m) (i : Nat) :
    total i (fun j => if plugged r (j+1)=plugged r j+1 then 0 else 1) + i = plugged r i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [total]
    rcases Rail_step r i with ⟨_,eq⟩|⟨_,eq⟩
    · rw [if_pos eq];omega
    rw [if_neg (by omega : plugged r (i+1)≠plugged r i+1)];omega

theorem Rails.gaps (r : Rails m) (i : Nat) :
    total i (fun j => if plugged r (j+1)=plugged r j+1 then 0 else 1) ≤ m := by
  have z := r.shifts i
  have p := r.near i
  omega

noncomputable def railMask (m : Nat) (f : Nat → Nat) (i : Nat) : Bool := by
  let _ := Classical.propDecidable (∃ j, j<m ∧ f j=i)
  exact if ∃ j, j<m ∧ f j=i then true else false

theorem on_mask (f : Nat → Nat) : railMask m f i=true ↔ ∃ j, j<m ∧ f j=i := by
  unfold railMask
  split
  · rename_i p;simp [p]
  · rename_i p;simp [p]

def SeparateRows (m : Nat) (f : Nat → Nat) : Prop :=
  (∀ j, j<m → 0<f j) ∧ ∀ i j, i<m → j<m → f j≠f i+1

noncomputable def rails (f : Nat → Nat) (a : SeparateRows m f) : Rails m where
  hit := railMask m f
  separate := by
    intro i h
    obtain ⟨j,hj,eq⟩ := (on_mask f).mp h
    cases p : railMask m f (i+1)
    · rfl
    obtain ⟨u,hu,z⟩ := (on_mask f).mp p
    exact False.elim (a.2 _ _ hj hu (by rw [eq,z]))
  top := by
    cases p : railMask m f 0
    · rfl
    obtain ⟨j,hj,q⟩ := (on_mask f).mp p
    have := a.1 j hj;omega
  totalHits := by
    intro i
    have charge : total i (fun t => if railMask m f t then 1 else 0) ≤
        total i (fun t => total m (fun j => if t=f j then 1 else 0)) := by
      apply total_mono
      intro t _
      split
      · rename_i h
        obtain ⟨j,hj,e⟩ := (on_mask f).mp h
        have u := Freight.value_below (F:=fun j => if t=f j then 1 else 0) j hj
        simpa only [e,if_true] using u
      exact Nat.zero_le _
    rw [transpose i m (fun t j => if t=f j then 1 else 0)] at charge
    refine Nat.le_trans charge (Nat.le_trans (total_mono _ (g:=fun _ => 1) ?_) ?_)
    · intro j _
      rw [one_cell];dsimp only;split <;>omega
    rw [total_const,Nat.mul_one];omega

theorem not_wire {f : Nat → Nat} (a : SeparateRows m f) (i : Nat) (hj : j<m) :
    plugged (rails f a) i≠f j := by
  intro eq
  have u : railMask m f (plugged (rails f a) i)=true := (on_mask _).mpr ⟨_,hj,eq.symm⟩
  have w : railMask m f (plugged (rails f a) i)=false := (rails f a).clear _
  rw [u] at w;contradiction

#print axioms Rails.near
#print axioms Rails.gaps
#print axioms not_wire
end Rated
