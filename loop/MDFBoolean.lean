-- SPDX-License-Identifier: MIT
-- 有序 NAND 电路。输入名任意，门编号从 0 至 q-1，所有连线指向较小编号。
import MDFFormulaCount
namespace MDFlow.Boolean
open DirectedTRVB
abbrev Signal (I : Type) (q : Nat) := Sum I (Fin q)

inductive Rule (I : Type) (q : Nat)
  | fixed (b : Bool)
  | nand (x y : Signal I q)
  deriving DecidableEq, Repr

structure Circuit (I : Type) (q : Nat) where
  inputs : Enum I
  gates : Fin q → Rule I q
  target : Signal I q

variable {I : Type} {q : Nat}

def visible (d : Nat) : Signal I q → Prop
  | .inl _ => True
  | .inr i => i.val<d

def Rule.allowed (d : Nat) : Rule I q → Prop
  | .fixed _ => True
  | .nand x y => visible d x ∧ visible d y

def Rule.run (w : Signal I q → Bool) : Rule I q → Bool
  | .fixed b => b
  | .nand x y => !(w x && w y)

theorem Rule.agree {d k : Nat} {w u : Signal I q → Bool} {r : Rule I q}
    (h : r.allowed k) (b : k≤d) (p : ∀ z,visible d z → w z=u z) :
    r.run w=r.run u := by
  have a : ∀ z : Signal I q, visible k z → visible d z := by
    intro z
    cases z with
    | inl _ => exact id
    | inr j => exact fun v => Nat.lt_of_lt_of_le v b
  cases r with
  | fixed _ => rfl
  | nand x y =>
    dsimp only [run]
    rw [p x (a x h.1),p y (a y h.2)]

namespace Circuit
variable (C : Circuit I q)

def Ordered := ∀ j,(C.gates j).allowed j.val

def round (x : I → Bool) : Nat → Signal I q → Bool
  | 0,.inl i => x i
  | 0,.inr _ => false
  | _+1,.inl i => x i
  | d+1,.inr j => (C.gates j).run (round x d)

def eval (x : I → Bool) := C.round x q
def accepts (x : I → Bool) := C.eval x C.target
def read (w : Signal I q → Bool) : I → Bool := fun i => w (.inl i)
def stable (w : Signal I q → Bool) := ∀ j,w (.inr j)=(C.gates j).run w

theorem input (x : I → Bool) (d : Nat) (i : I) : C.round x d (.inl i)=x i := by
  cases d <;> rfl

theorem ready (h : C.Ordered) (x : I → Bool) (d : Nat) :
    ∀ z,visible d z → C.round x d z=C.round x (d+1) z := by
  induction d with
  | zero =>
    rintro (i|j) t
    · rfl
    · exact False.elim (Nat.not_lt_zero _ t)
  | succ d ih =>
    rintro (i|j) t
    · rfl
    · exact Rule.agree (h j) (Nat.le_of_lt_succ t) ih

theorem sound (h : C.Ordered) (x : I → Bool) : C.stable (C.eval x) := by
  intro j
  unfold eval
  exact C.ready h x q (.inr j) j.isLt

theorem forced (h : C.Ordered) {w : Signal I q → Bool} (s : C.stable w) (d : Nat) :
    ∀ z,visible d z → C.round (read w) d z=w z := by
  induction d with
  | zero =>
    rintro (i|j) t
    · rfl
    · exact False.elim (Nat.not_lt_zero _ t)
  | succ d ih =>
    rintro (i|j) t
    · rfl
    · exact (Rule.agree (h j) (Nat.le_of_lt_succ t) ih).trans (s j).symm

theorem inverse (h : C.Ordered) {w : Signal I q → Bool} (s : C.stable w) :
    C.eval (read w)=w := by
  funext z
  exact C.forced h s q z (by cases z with
    | inl _ => trivial
    | inr j => exact j.isLt)

theorem read_eval (x : I → Bool) : read (C.eval x)=x :=
  funext (C.input x q)

#print axioms sound
#print axioms inverse
end Circuit
end MDFlow.Boolean
