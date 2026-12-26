-- SPDX-License-Identifier: MIT
import GridMiddleWord

/-!
比较全部可见位与首份原字，直接使用二元真值表作等值或反值检验。
方向位同时充当检验结果。这使原公式和检验式在语法树中都只出现一次。
-/
namespace Grid.Duo.Middle
open Physical PuzzleLogic PuzzleLogic.Form SwitchCost
variable {q r d : Nat}

abbrev Wire (q r d : Nat) := PuzzleLogic.Raw (width q d) r

def line (r : Nat) (j : Fin (width q d)) : Wire q r d := some (.inl j)

def gate (r : Nat) (hd : 1≤d) (i : Fin (q*d)) : Wire q r d :=
  line r (start hd (base i))

def marker (q r : Nat) (hd : 1≤d) : Form (Wire q r d) :=
  yes (each fun i : Fin (q*d) => equal (atom (line r (leftIdx _ i))) (atom (gate r hd i)))
    (each fun i : Fin (q*d) =>
      op (fun a b => a == (!b)) (atom (line r (rightIdx _ i))) (atom (gate r hd i)))

def renameInput (r : Nat) (hd : 1≤d) : Sum (Fin q) (Fin r) → Wire q r d
  | .inl i => line r (start hd i)
  | .inr i => some (.inr i)

def formula (f : Statement q (Fin r)) (hd : 1≤d) : Form (Wire q r d) :=
  yes (equal (atom none) (marker q r hd))
    (either (neg (atom none)) (f.rename (renameInput r hd)))

theorem test (hd : 1≤d) (w : Code q d) :
    Matched hd w ↔
      (∀ i : Fin (q*d), w (leftIdx _ i)=read hd w (base i)) ∧
      (∀ i : Fin (q*d), w (rightIdx _ i)= !(read hd w (base i))) := by
  constructor
  · intro e
    constructor
    · intro i
      exact (congrFun e (leftIdx _ i)).trans (catL _ _ i)
    intro i
    exact (congrFun e (rightIdx _ i)).trans (catR _ _ i)
  intro h
  have l : headPart (q*d) (q*d) w=copies d (read hd w) := funext h.1
  have r : tailPart (q*d) (q*d) w=anti (copies d (read hd w)) := funext h.2
  rw [Matched,center,←r,←l,cat_both]

theorem marker_eval (hd : 1≤d) (w : Code q d) (z : Bool) (y : Bits r) :
    eval (rawInput z w y) (marker q r hd)=true ↔ Matched hd w := by
  rw [marker,eval_yes,Bool.and_eq_true,each_eval,each_eval,test]
  apply and_congr
  · apply forall_congr'
    intro i
    change (w (leftIdx _ i) == read hd w (base i))=true ↔ _
    exact beq_iff_eq _ _
  apply forall_congr'
  intro i
  change (w (rightIdx _ i) == !(read hd w (base i)))=true ↔ _
  exact beq_iff_eq _ _

theorem eval_formula (f : Statement q (Fin r)) (hd : 1≤d)
    (w : Code q d) (z : Bool) (y : Bits r) :
    Directed (formula f hd) w (z,y) ↔
      (z=true ↔ Matched hd w) ∧ (Matched hd w → Holds f (read hd w) y) := by
  let e := rawInput z w y
  have rename : (fun i => e (renameInput r hd i))=labels (read hd w) y := by
    funext i
    cases i <;> rfl
  have at_root : e none=z := rfl
  have mark : eval e (marker q r hd)=true ↔ Matched hd w := marker_eval hd w z y
  change eval e (formula f hd)=true ↔ _
  simp only [formula,eval_yes,eval_equal,eval_atom,at_root,eval_either,eval_neg,rename_eval,
    rename,Holds,←mark]
  cases z <;> cases eval e (marker q r hd) <;> simp

#print axioms test
#print axioms marker_eval
#print axioms eval_formula

theorem each_exact {I : Type} {n : Nat} (f : Fin n → Form I)
    (cost : ∀ i, (f i).size=3) : (each f).size=4*n+1 := by
  have loop (xs : List (Fin n)) : (every f xs).size=4*xs.length+1 := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [every,yes,Form.size,cost,ih,List.length_cons]
      omega
  rw [each,loop,indices_length]

theorem marker_size (q r : Nat) (hd : 1≤d) :
    (marker q r hd).size=4*width q d+3 := by
  rw [marker,yes,Form.size,each_exact,each_exact,width]
  · omega
  · intro i; rfl
  intro i; rfl

theorem formula_size (f : Statement q (Fin r)) (hd : 1≤d) :
    (formula f hd).size=f.size+4*width q d+10 := by
  change (1+(marker q r hd).size+1)+(3+(f.rename (renameInput r hd)).size+1)+1=_
  rw [marker_size,rename_size]
  omega

#print axioms marker_size
#print axioms formula_size

end Grid.Duo.Middle
