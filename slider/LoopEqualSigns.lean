-- SPDX-License-Identifier: MIT
import LoopLengthSign

/-!
左乘一个共同置换不改变任何差异位置，也不改变补全数。
以左端点为共同置换，任意同号的补全集变成全偶的补全集。
-/
namespace LoopLock.Odd
open PuzzleLogic SwitchCost Grid.Space SlideCore.Finishing
variable {D L : List SlideCore.Cell} {A B P Q F G : SlideCore.Board}

theorem product (p : Perm P) (q : Perm Q) : Perm (P ∘ Q) := by
  refine ⟨fun _ _ e => q.1 _ _ (p.1 _ _ e),?_⟩
  intro y
  obtain ⟨x,hx⟩ := p.2 y
  obtain ⟨z,hz⟩ := q.2 x
  exact ⟨z,(congrArg P hz).trans hx⟩

theorem inverse (p : Perm P) :
    ∃ G, Perm G ∧ (∀ x, G (P x)=x) ∧ (∀ y, P (G y)=y) := by
  let G := fun y => Classical.choose (p.2 y)
  have g (y) : P (G y)=y := Classical.choose_spec (p.2 y)
  have f (x) : G (P x)=x := p.1 _ _ (g _)
  exact ⟨G,⟨fun x y e => (g x).symm.trans ((congrArg P e).trans (g y)),fun x => ⟨_,f x⟩⟩,f,g⟩

theorem after (p : Perm F) (f : Filled P Q A) : Filled (F ∘ P) (F ∘ Q) (F ∘ A) :=
  ⟨product p f.1,fun i => (f.2 i).imp (congrArg F) (congrArg F)⟩

theorem before (g : Perm G) (inv : ∀ x, G (F x)=x)
    (f : Filled (F ∘ P) (F ∘ Q) A) : Filled P Q (G ∘ A) := by
  refine ⟨product g f.1,?_⟩
  intro i
  rcases f.2 i with e|e
  · exact .inl ((congrArg G e).trans (inv _))
  exact .inr ((congrArg G e).trans (inv _))

theorem classify_sign {s : Bool} (p : Perm P) (q : Perm Q)
    (all : ∀ A, Filled P Q A → On D A ∧ sign D A=s) (cover : Covers L P Q) :
    ∃ m, 3*m≤L.length ∧ ∃ draw : Bits m → SlideCore.Board, Cube draw (Filled P Q) := by
  obtain ⟨G,g,inv,inv'⟩ := inverse p
  have left := all P (lhs p Q)
  have even : AllEven D (P ∘ P) (P ∘ Q) := by
    intro A f
    have u := before g inv f
    have right := all _ u
    have eq : A=P ∘ (G ∘ A) := funext fun x => (inv' _).symm
    rw [eq]
    refine ⟨comp_on left.1 right.1,?_⟩
    have j : Inj P := fun {_ _} e => p.1 _ _ e
    have k : Inj (G ∘ A) := fun {_ _} e => u.1.1 _ _ e
    rw [compose j k left.1 right.1,left.2,right.2]
    cases s <;> rfl
  have live : Covers L (P ∘ P) (P ∘ Q) :=
    fun x ne => cover x (fun e => ne (congrArg P e))
  obtain ⟨m,lim,d,c⟩ := classify (product p p) _ _ (Nat.le_refl _) (product p q) even live
  refine ⟨m,lim,fun z => G ∘ d z,?_,fun z => before g inv (c.ok z),?_⟩
  · intro x y e
    exact c.one _ _ (funext fun i => g.1 _ _ (congrFun e i))
  intro A f
  obtain ⟨x,e⟩ := c.onto _ (after p f)
  exact ⟨x,funext fun i => (congrArg G (congrFun e i)).trans (inv _)⟩

#print axioms classify_sign

end LoopLock.Odd
