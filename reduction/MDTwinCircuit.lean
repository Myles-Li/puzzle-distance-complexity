-- SPDX-License-Identifier: MIT
import MDFBoolean
/-!
给任意电路加两个输入和四个与非门。首位为 0 时输出第二位，
首位为 1 时保持原输出。两个公开输入的输出总是一真一假。
-/
namespace MDFlow.Boolean.Twin
open DirectedTRVB
variable {I : Type} {q : Nat}

abbrev Label (I : Type) := Option (Option I)
abbrev Wire (I : Type) (q : Nat) := Signal (Label I) (q+4)
abbrev Part (I : Type) (q : Nat) := Rule (Label I) (q+4)

def raiseIndex (j : Fin q) : Fin (q+4) := ⟨j.val,by omega⟩
def raise : Signal I q → Wire I q
  | .inl i => .inl (some (some i))
  | .inr j => .inr (raiseIndex j)

def lift : Rule I q → Part I q
  | .fixed b => .fixed b
  | .nand x y => .nand (raise x) (raise y)

theorem visible_up (k : Nat) (z : Signal I q) (h : visible k z) : visible k (raise z) := by
  cases z <;> exact h

theorem lifted (k : Nat) (r : Rule I q) (h : r.allowed k) : (lift r).allowed k := by
  cases r with
  | fixed _ => trivial
  | nand u v => exact ⟨visible_up _ _ h.1,visible_up _ _ h.2⟩

theorem run (w : Wire I q → Bool) (r : Rule I q) :
    (lift r).run w=r.run (w ∘ raise) := by cases r <;> rfl

def g0 (q : Nat) : Fin (q+4) := ⟨q,by omega⟩
def g1 (q : Nat) : Fin (q+4) := ⟨q+1,by omega⟩
def g2 (q : Nat) : Fin (q+4) := ⟨q+2,by omega⟩
def g3 (q : Nat) : Fin (q+4) := ⟨q+3,by omega⟩

variable (D : Circuit I q)

def gates (i : Fin (q+4)) : Part I q :=
  if h : i.val<q then lift (D.gates ⟨i.val,h⟩)
  else if i.val=q then .nand (.inl none) (.inl none)
  else if i.val=q+1 then .nand (.inl none) (raise D.target)
  else if i.val=q+2 then .nand (.inr (g0 q)) (.inl (some none))
  else .nand (.inr (g1 q)) (.inr (g2 q))

def select : Circuit (Label I) (q+4) :=
  ⟨optional (optional D.inputs),gates D,.inr (g3 q)⟩

theorem size : (select D).inputs.seq.length=D.inputs.seq.length+2 := by
  simp only [select,optional_size]

theorem ordered (h : D.Ordered) : (select D).Ordered := by
  intro i
  change (gates D i).allowed _
  unfold gates
  split
  · exact lifted _ _ (h _)
  split
  · exact ⟨trivial,trivial⟩
  split
  · refine ⟨trivial,?_⟩
    cases D.target with
    | inl _ => trivial
    | inr j => change j.val<i.val;omega
  split
  · exact ⟨show q<i.val by omega,trivial⟩
  exact ⟨show q+1<i.val by omega,show q+2<i.val by omega⟩

def input (s b : Bool) (x : I → Bool) : Label I → Bool
  | none => s
  | some none => b
  | some (some i) => x i

def original (x : Label I → Bool) (i : I) := x (some (some i))

theorem unpack (x : Label I → Bool) :
    input (x none) (x (some none)) (original x)=x := by
  funext i
  rcases i with _|(_|i) <;> rfl

theorem old (h : D.Ordered) (x : Label I → Bool) :
    (select D).eval x ∘ raise=D.eval (original x) := by
  let w := (select D).eval x
  have ok : (select D).stable w := (select D).sound (ordered D h) x
  have s : D.stable (w ∘ raise) := by
    intro j
    have e := ok (raiseIndex j)
    change w (.inr (raiseIndex j))=(gates D (raiseIndex j)).run w at e
    rw [gates,dif_pos (show (raiseIndex j).val<q from j.isLt),run] at e
    exact e
  have q := D.inverse h s
  have t : Circuit.read (w ∘ raise)=original x := by
    funext i
    exact (select D).input x _ (some (some i))
  rw [t] at q
  exact q.symm

theorem logic (s b t : Bool) :
    (!((!(s && t)) && (!((!(s && s)) && b))))=(if s then t else b) := by
  cases s <;> cases b <;> cases t <;> decide

theorem answer (h : D.Ordered) (x : Label I → Bool) :
    (select D).accepts x=if x none then D.accepts (original x) else x (some none) := by
  let w := (select D).eval x
  have ok : (select D).stable w := (select D).sound (ordered D h) x
  have a : ∀ j, w (.inr j)=(gates D j).run w := ok
  have b : ∀ i, w (.inl i)=x i := (select D).input x _
  have t : w (raise D.target)=D.accepts (original x) := congrFun (old D h x) D.target
  have s0 : gates D (g0 q)=.nand (.inl none) (.inl none) := by simp [gates,g0]
  have s1 : gates D (g1 q)=.nand (.inl none) (raise D.target) := by
    simp [gates,g1] <;> repeat (first | rfl | split | omega)
  have s2 : gates D (g2 q)=.nand (.inr (g0 q)) (.inl (some none)) := by
    simp [gates,g2] <;> repeat (first | rfl | split | omega)
  have s3 : gates D (g3 q)=.nand (.inr (g1 q)) (.inr (g2 q)) := by
    simp [gates,g3] <;> repeat (first | rfl | split | omega)
  have r (i j : Wire I q) : (Rule.nand i j).run w=(!(w i && w j)) := rfl
  change w (.inr (g3 q))=_
  rw [a,s3,r,a,s1,r,b,t,a,s2,r,a,s0,r,b,b]
  exact logic _ _ _

theorem both (h : D.Ordered) (b : Bool) :
    (select D).accepts (input false b (fun _ => false))=b := by
  rw [answer D h]
  rfl

#print axioms answer
#print axioms both
end MDFlow.Boolean.Twin
