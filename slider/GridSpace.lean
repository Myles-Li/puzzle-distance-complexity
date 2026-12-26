-- SPDX-License-Identifier: MIT
import GridPairs
import GridMask
import HammingVerifier

/-!
任意两张表，若每个补全都可以从相同的空格位置回到标准盘，
则全部补全恰对应若干自由位。每多一位至少要多三个活动格。
-/
namespace Grid.Space
open Physical PuzzleLogic SwitchCost
variable {n : Nat} {β i : Pos n} {P Q : Board n}

def Good (β : Pos n) (P Q : Board n) :=
  ∀ A, Filled P Q A → Reach (physical β) A

def Covers (L : List (Pos n)) (P Q : Board n) :=
  ∀ x, P x≠Q x → x ∈ L

theorem remove (p : Perm P) (q : Perm Q) (all : Good β P Q) (d : P i≠Q i)
    {L : List (Pos n)} (cover : Covers L P Q) :
    ∃ U : List (Pos n), U.length+3=L.length ∧ Covers U P (fixed P Q i) := by
  have at_i : P i≠mix P Q i Q P i := by
    rw [hit (Locked.self P Q i)]
    exact d
  have cond (x : Pos n) (h : P x ≠ mix P Q i Q P x) :
      x∈L ∧ P x=fixed P Q i x := by
    by_cases e : Locked P Q i x
    · rw [hit e] at h
      exact ⟨cover x h,(hit e).symm⟩
    exact False.elim (h (miss e).symm)
  obtain ⟨j,k,a,b,c,ej,ek⟩ :=
    three (all _ (lhs p Q)) (all _ (joined p q (rhs P q) (lhs p Q) i)) at_i
  obtain ⟨hi,li⟩ := cond i at_i
  obtain ⟨hj,lj⟩ := cond j ej
  obtain ⟨hk,lk⟩ := cond k ek
  obtain ⟨U,su,hu⟩ := omit hi
  obtain ⟨V,sv,hv⟩ := omit (hu j (Ne.symm a) hj)
  obtain ⟨W,sw,hw⟩ := omit (hv k (Ne.symm c) (hu k (Ne.symm b) hk))
  refine ⟨W,by omega,?_⟩
  intro x e
  have eq : P x≠Q x := fun h => e
    (((fixed_ok p q i).2 x).elim Eq.symm (fun h' => h.trans h'.symm))
  apply hw x (by intro here; subst x; exact e lk)
  apply hv x (by intro here; subst x; exact e lj)
  apply hu x (by intro here; subst x; exact e li)
  exact cover x eq

theorem classify (p : Perm P) (u : Nat)
    (L : List (Pos n)) (len : L.length≤u)
    (q : Perm Q) (all : Good β P Q) (live : Covers L P Q) :
    ∃ m, 3*m≤L.length ∧ ∃ draw : Bits m → Board n, Cube draw (Filled P Q) := by
  induction u generalizing Q L with
  | zero =>
    have eq : P=Q := by
      funext x
      exact Classical.byContradiction fun e => by
        have mem := live x e
        cases L <;> simp_all
    subst Q
    exact ⟨0,Nat.zero_le _,_,singleton p⟩
  | succ u ih =>
    by_cases diff : ∃ i, P i≠Q i
    · obtain ⟨i,d⟩ := diff
      obtain ⟨U,su,hu⟩ := remove p q all d live
      have sub : Good β P (fixed P Q i) := fun A a => all _ (included p q a)
      obtain ⟨m,small,draw,bij⟩ := ih U (by omega) (fixed_ok p q i).1 sub hu
      exact ⟨m+1,by omega,_,grow p q d bij⟩
    have eq : P=Q := funext (fun x => Classical.byContradiction fun h => diff ⟨x,h⟩)
    subst Q
    exact ⟨0,Nat.zero_le _,_,singleton p⟩

theorem capacity (p : Perm P) (q : Perm Q) (all : Good β P Q) {r : Nat}
    (active : Number (fun x => P x≠Q x) r) :
    ∃ m, 3*m≤r ∧ Number (Filled P Q) (2^m) := by
  obtain ⟨l,h,len⟩ := active
  have h' : Covers l P Q := fun x e => (h.2 x).mpr e
  obtain ⟨m,small,_,cube⟩ := classify p r l (Nat.le_of_eq len) q all h'
  exact ⟨m,len ▸ small,cube.countAll⟩

#print axioms remove
#print axioms classify
#print axioms capacity

end Grid.Space
