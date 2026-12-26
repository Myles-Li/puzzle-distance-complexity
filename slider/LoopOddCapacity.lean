-- SPDX-License-Identifier: MIT
import LoopOddTurn
import HammingVerifier

/-!
全部补全同为偶置换时，每个独立选择至少占三格。
这里对任意有限支撑的非负整点置换使用已有的双表分解，不要求棋盘形状。
-/
namespace LoopLock.Odd
open SlideCore.Finishing PuzzleLogic SwitchCost Grid.Space
variable {D L : List SlideCore.Cell} {x y i : SlideCore.Cell} {A B P Q : SlideCore.Board}

def Regular (D : List SlideCore.Cell) (A : SlideCore.Board) := On D A ∧ sign D A=false

theorem in_range (p : Regular D A) (q : Regular D B) (diff : A x≠B x) : x∈D := by
  by_cases e : A x=x
  · exact q.1 _ (fun f => diff (e.trans f.symm))
  exact p.1 _ e

theorem in_image (a : Inj A) (p : Regular D A) (m : x∈D) : A x∈D := by
  by_cases e : A x=x
  · exact e.symm ▸ m
  exact p.1 _ (a.moved e)

theorem three (p : Regular D A) (q : Regular D B) (a : Perm A) (b : Perm B)
    (diff : A x≠B x) :
    ∃ y z, x≠y ∧ x≠z ∧ y≠z ∧ A y≠B y ∧ A z≠B z := by
  obtain ⟨y,xy⟩ := a.2 (B x)
  have i : x≠y := by intro h; subst y; exact diff xy
  have j : A y≠B y := fun h => i (b.1 _ _ (xy.symm.trans h))
  obtain ⟨z,xz⟩ := b.2 (A x)
  have k : x≠z := by intro h; subst z; exact diff xz.symm
  have l : A z≠B z := fun h => k (a.1 _ _ (xz.symm.trans h.symm))
  by_cases ne : y=z
  · subst z
    by_cases extra : ∃ u, x≠u ∧ y≠u ∧ A u≠B u
    · obtain ⟨u,e,f,g⟩ := extra
      exact ⟨y,u,i,e,f,j,g⟩
    have equal : SlideCore.swap x y A=B := by
      funext u
      by_cases hx : u=x
      · subst u
        simp [SlideCore.swap,SlideCore.exchange,xy]
      by_cases hy : u=y
      · subst u
        simp [SlideCore.swap,SlideCore.exchange,hx,xz]
      have eq : A u=B u := Classical.byContradiction
        (fun h => extra ⟨u,Ne.symm hx,Ne.symm hy,h⟩)
      simp [SlideCore.swap,SlideCore.exchange,hx,hy,eq]
    have inj : Inj A := fun {_ _} h => a.1 _ _ h
    have hx := in_image inj p (in_range p q diff)
    have hy := in_image inj p (in_range p q j)
    have flip := sign_flip inj p.1 hx hy (fun e => i (inj e))
    rw [←at_input inj,equal,p.2,q.2] at flip
    cases flip
  exact ⟨y,z,i,k,ne,j,l⟩

def AllEven (D : List SlideCore.Cell) (P Q : SlideCore.Board) :=
  ∀ A, Filled P Q A → Regular D A

def Covers (L : List SlideCore.Cell) (P Q : SlideCore.Board) :=
  ∀ x, P x≠Q x → x ∈ L

theorem remove (p : Perm P) (q : Perm Q) (all : AllEven D P Q) (d : P i≠Q i)
    {L : List SlideCore.Cell} (cover : Covers L P Q) :
    ∃ U : List SlideCore.Cell, U.length+3=L.length ∧ Covers U P (fixed P Q i) := by
  have at_i : P i≠mix P Q i Q P i := by
    rw [Grid.Space.hit (Locked.self P Q i)]
    exact d
  have cond (x : SlideCore.Cell) (h : P x ≠ mix P Q i Q P x) :
      x∈L ∧ P x=fixed P Q i x := by
    by_cases e : Locked P Q i x
    · rw [Grid.Space.hit e] at h
      exact ⟨cover x h,(Grid.Space.hit e).symm⟩
    exact False.elim (h (Grid.Space.miss e).symm)
  obtain ⟨j,k,a,b,c,ej,ek⟩ :=
    three (all _ (lhs p Q)) (all _ (joined p q (rhs P q) (lhs p Q) i)) p
      (joined p q (rhs P q) (lhs p Q) i).1 at_i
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
    (L : List SlideCore.Cell) (len : L.length≤u)
    (q : Perm Q) (all : AllEven D P Q) (live : Covers L P Q) :
    ∃ m, 3*m≤L.length ∧ ∃ draw : Bits m → SlideCore.Board, Cube draw (Filled P Q) := by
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
      have sub : AllEven D P (fixed P Q i) := fun A a => all _ (included p q a)
      obtain ⟨m,small,draw,bij⟩ := ih U (by omega) (fixed_ok p q i).1 sub hu
      exact ⟨m+1,by omega,_,grow p q d bij⟩
    have eq : P=Q := funext (fun x => Classical.byContradiction fun h => diff ⟨x,h⟩)
    subst Q
    exact ⟨0,Nat.zero_le _,_,singleton p⟩

#print axioms three
#print axioms remove
#print axioms classify

end LoopLock.Odd
