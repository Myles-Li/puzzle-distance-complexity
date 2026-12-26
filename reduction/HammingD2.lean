-- SPDX-License-Identifier: MIT
import HammingMatrix

/-! 第二层差类的两单位费用公式。第一位检验至少一项失败，第二位检验两项均失败。 -/
namespace PuzzleLogic
open SwitchCost Form
variable {I J : Type} {s t a b : Nat}

def runForm (f : Statement s I) (x : Bits s) (y : I → Bool) : Bool :=
  eval (labels x y) f

abbrev Dual (I J : Type) := Sum I (Sum I J)
abbrev DualVal (I J : Type) := (I → Bool) × (I → Bool) × (J → Bool)
abbrev DualWidth (s t : Nat) := s+(s+t)

def asDual (w : Dual I J → Bool) : DualVal I J :=
  (fun i => w (.inl i),fun i => w (.inr (.inl i)),fun j => w (.inr (.inr j)))

def fromDual (w : DualVal I J) : Dual I J → Bool := labels w.1 (labels w.2.1 w.2.2)

@[simp] theorem dual_restore (w : DualVal I J) : asDual (fromDual w)=w := rfl

def dualLeft (t : Nat) (J : Type) (A : Statement s I) :
    Statement (DualWidth s t) (Dual I J) :=
  A.rename (bothMap (leftIdx (s+t)) Sum.inl)

def dualMid (t : Nat) (J : Type) (A : Statement s I) :
    Statement (DualWidth s t) (Dual I J) :=
  A.rename (bothMap (fun i => rightIdx s (leftIdx t i)) (fun i => .inr (.inl i)))

def dualRight (s : Nat) (I : Type) (B : Statement t J) :
    Statement (DualWidth s t) (Dual I J) :=
  B.rename (bothMap (fun i => rightIdx s (rightIdx s i)) (fun j => .inr (.inr j)))

def twoFees (A : Statement s I) (B : Statement t J) (i : Fin 2) :
    Statement (DualWidth s t) (Dual I J) :=
  let p := neg (dualLeft t J A)
  let q := neg (yes (dualMid t J A) (dualRight s I B))
  if i.val=0 then either p q else yes p q

def dualCost (A : Statement s I) (B : Statement t J) (x : Bits (DualWidth s t))
    (w : Dual I J → Bool) := d2Cost (runForm A) (runForm B) x (asDual w)

theorem truthTwo (x y : Bool) (i : Fin 2) :
    (if i.val=0 then x || y else x && y)=unary 2 (x.toNat+y.toNat) i := by
  by_cases a : i.val=0
  · cases x <;> cases y <;> simp [unary,a]
  have b : i.val=1 := by omega
  cases x <;> cases y <;> simp [unary,b]

theorem twoFees_eval (A : Statement s I) (B : Statement t J) (x : Bits (DualWidth s t))
    (w : Dual I J → Bool) (i : Fin 2) :
    eval (labels x w) (twoFees A B i)=unary 2 (dualCost A B x w) i := by
  let y := tailPart s (s+t) x
  have ea : (fun j => labels x w (bothMap (leftIdx (s+t)) Sum.inl j))=
      labels (headPart s (s+t) x) (asDual w).1 := by
    funext j
    cases j <;> rfl
  have eb : (fun j => labels x w (bothMap (fun i => rightIdx s (leftIdx t i))
        (fun i => .inr (.inl i)) j))=labels (headPart s t y) (asDual w).2.1 := by
    funext j
    cases j <;> rfl
  have ec : (fun j => labels x w (bothMap (fun i => rightIdx s (rightIdx s i))
        (fun j => .inr (.inr j)) j))=labels (tailPart s t y) (asDual w).2.2 := by
    funext j
    cases j <;> rfl
  unfold twoFees
  dsimp only
  rw [apply_ite (eval (labels x w))]
  simp only [dualLeft,dualMid,dualRight,eval_either,eval_yes,eval_neg,rename_eval,ea,eb,ec]
  exact truthTwo _ _ _

theorem twoFees_size (A : Statement s I) (B : Statement t J) (i : Fin 2) :
    (twoFees A B i).size=2*A.size+B.size+6 := by
  simp only [twoFees,dualLeft,dualMid,dualRight]
  split <;> simp only [either,yes,neg,size,rename_size] <;> omega

def dualGraph (A : Statement s I) (B : Statement t J) : CostGraph (DualWidth s t) 2 (Dual I J) :=
  graphForm (.lit true) (twoFees A B)

theorem dualGraph_eval (A : Statement s I) (B : Statement t J) :
    Represents (dualGraph A B) free (dualCost A B) := by
  have g := graph_eval (.lit true) (twoFees A B) (dualCost A B)
    (fun x y _ i => twoFees_eval _ _ x y i)
  intro x z y
  exact (g x z y).trans (by simp [Holds,free])

theorem dualGraph_size (A : Statement s I) (B : Statement t J) :
    (dualGraph A B).size ≤ 4*A.size+2*B.size+21 := by
  have h := graph_size (.lit true) (twoFees A B)
    (fun i => Nat.le_of_eq (twoFees_size _ _ i))
  unfold dualGraph
  change (graphForm (.lit true) (twoFees A B)).size ≤ 1+2*((2*A.size+B.size+6)+3)+2 at h
  omega

def dualChange (A : Statement s I) (B : Statement t J) :
    Change (matrix 2 free (d2Cost (runForm A) (runForm B)))
      (matrix 2 free (dualCost A B)) where
  expand _ := fromDual
  project _ := asDual
  good _ _ h := h
  sound _ _ h := h

def dualNet (u : Indexing I a) (v : Indexing J b) (A : Statement s I) (B : Statement t J) :=
  matrixNet (u.sum (u.sum v)) (dualGraph A B)

def dualNetChange (u : Indexing I a) (v : Indexing J b) (A : Statement s I) (B : Statement t J) :
    Change (matrix 2 free (d2Cost (runForm A) (runForm B))) (Holds (dualNet u v A B)) :=
  (dualChange A B).comp (netChange _ (dualGraph_eval A B))

theorem dualNet_size (u : Indexing I a) (v : Indexing J b) (A : Statement s I) (B : Statement t J) :
    (dualNet u v A B).size ≤ 4*A.size+2*B.size+21+MatrixOverhead (DualWidth s t) 2 :=
  Nat.le_trans (matrixNet_size _ _) (Nat.add_le_add_right (dualGraph_size _ _) _)

#print axioms twoFees_eval
#print axioms dualGraph_eval
#print axioms dualNetChange
#print axioms dualNet_size
end PuzzleLogic
