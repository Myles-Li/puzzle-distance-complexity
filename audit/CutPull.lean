-- SPDX-License-Identifier: MIT
-- 变量可先删减再重标。删除和重新标号不改变两个字段的长度。
import CutRank
set_option maxHeartbeats 1200000
namespace LiteralLength
variable {F G : Field} {i j n r s u : Nat} {f : Nat → Nat}

def Injective (n : Nat) (f : Nat → Nat) :=
  ∀ i j, i<n → j<n → f i=f j → i=j

noncomputable def inv (n : Nat) (f : Nat → Nat) (z : Nat) : Option Nat := by
  let _ : Decidable (∃ i, i<n ∧ f i=z) := Classical.propDecidable _
  exact if h : ∃ i, i<n ∧ f i=z then some (Classical.choose h) else none

theorem inv_iff (p : Injective n f) (hi : i<n) (z : Nat) :
    inv n f z=some i ↔ z=f i := by
  unfold inv
  split
  · rename_i h
    have h' := Classical.choose_spec h
    constructor
    · intro e
      injection e with a
      rw [←h'.2,a]
    intro e
    exact congrArg some (p _ _ h'.1 hi (h'.2.trans e))
  rename_i h
  exact ⟨fun q => by contradiction,fun e => False.elim (h ⟨_,hi,e.symm⟩)⟩

noncomputable def reindex (n : Nat) (f : Nat → Nat) (w : Wire) : Wire :=
  match w with
  | none => none
  | some (j,b) => (inv n f j).map (fun x => (x,b))

noncomputable def pull (n : Nat) (f : Nat → Nat) (F : Field) : Field :=
  fun e => reindex n f (F e)

theorem projected (p : Injective n f) (hi : i<n) (w : Wire) (e : Nat) :
    bitValue (reindex n f w) i e=bitValue w (f i) e ∧
    useBit (reindex n f w) i=useBit w (f i) := by
  rcases w with _|⟨z,b⟩
  · exact ⟨rfl,rfl⟩
  have ok := inv_iff p hi z
  cases h : inv n f z with
  | none =>
    have off : z≠f i := fun q => by have := (ok.mpr q).symm.trans h; contradiction
    simp [reindex,h,off,bitValue,useBit]
  | some j =>
    rw [h,Option.some.injEq] at ok
    simp [reindex,h,ok,bitValue,useBit]

theorem coeff_pull (p : Injective n f) (hi : i<n) (F : Field) (s : Nat) :
    coeff (pull n f F) i s=coeff F (f i) s := by
  induction s with
  | zero => rfl
  | succ s ih => rw [coeff,coeff,ih,pull,(projected p hi _ _).1]

theorem leading_pull (p : Injective n f) (hi : i<n) (F : Field) (s : Nat) :
    leading (pull n f F) i s=leading F (f i) s := by
  induction s with
  | zero => rfl
  | succ s ih => rw [leading,leading,ih,pull,(projected p hi _ s).2]

end LiteralLength
namespace LiteralLength
variable {F G : Field} {i j n r s u : Nat} {f : Nat → Nat} {a b : Int}

theorem score_pull (p : Injective n f) (hi : i<n) (F G : Field) (s u : Nat) (a b : Int) :
    score (pull n f F) (pull n f G) s u a b i=score F G s u a b (f i) := by
  rw [score,score,coeff_pull p hi,coeff_pull p hi]

theorem Ordered.pullback (p : Ordered F s r) (inc : ∀ i j, i<j → j<n → f i<f j)
    (ok : ∀ i, i<n → f i<r) : Ordered (pull n f F) s n := by
  have inj : Injective n f := by
    intro i j hi hj same
    rcases Nat.lt_or_ge i j with less|more
    · have := inc i j less hj;omega
    by_cases gt : j<i
    · have := inc j i gt hi;omega
    omega
  constructor
  · intro i hi;rw [leading_pull inj hi];exact p.1 _ (ok _ hi)
  intro i j hij hj
  rw [leading_pull inj (by omega : i<n),leading_pull inj hj]
  exact p.2 _ _ (inc i j hij hj) (ok j hj)

def skip (j i : Nat) := if i<j then i else i+1

theorem skip_inj (n j : Nat) : Injective n (skip j) := by
  intro x y _ _ eq
  unfold skip at eq
  split at eq <;> split at eq <;> omega

theorem skip_ok (j : Nat) (h : i<r-1) : skip j i<r ∧ skip j i≠j := by
  unfold skip;split <;>omega

theorem skip_grows (k : Nat) (h : i<j) : skip k i < skip k j := by
  unfold skip;split <;>split <;>omega

end LiteralLength
#print axioms LiteralLength.score_pull
#print axioms LiteralLength.Ordered.pullback
