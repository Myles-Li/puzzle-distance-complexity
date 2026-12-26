-- SPDX-License-Identifier: MIT
-- 以最短长度直接描述所有合法选择，坐标表在盘外的值可不同。
import UncertainTruth

namespace LoopLock.Quant
open Tables Choice Family.Net
variable {cs : SAT.Raw} {q : Nat} {A B : Board}

def sideN (cs : SAT.Raw) (q : Nat) := (net cs q).wideSide
def budgetK (cs : SAT.Raw) (q : Nat) := (net cs q).K
def Completion (cs : SAT.Raw) (q : Nat) (A : Board) :=
  Both (sideN cs q) (table cs q (Choice.off _)) (table cs q (Choice.on _)) A

def Shows (cs : SAT.Raw) (x : Fin q → Bool) (A : Board) :=
  Table (sideN cs q) ((net cs q).wideBoard x) A

theorem completed (h : SAT.Three cs) (x : Fin q → Bool) : Shows cs x (table cs q x) :=
  (triple_code q h).encode x

theorem available (q : Nat) (h : SAT.Three cs) :
    Completion cs q A ↔ ∃ x : Fin q → Bool, Shows cs x A :=
  (triple_code q h).images _ _ (completed h (Choice.off _)) (completed h (Choice.on _)) A

theorem found (h : SAT.Three cs) {x : Fin q → Bool} (a : Shows cs x A) : Completion cs q A :=
  (available q h).mpr ⟨_,a⟩

theorem alone (h : SAT.Three cs) {x y : Fin q → Bool} (a : Shows cs x A)
    (b : Shows cs y A) : x=y :=
  (triple_code q h).inject a b

theorem same_print (h : SAT.Three cs) {x : Fin q → Bool} (a : Shows cs x A)
    (b : Shows cs x B) : Agrees (sideN cs q) A B :=
  Table.unique a ((triple_code q h).perm x) b

theorem isometry (h : SAT.Three cs) {x y : Fin q → Bool} (a : Shows cs x A)
    (b : Shows cs y B) :
    ThreeWay.differences (sideN cs q) A B=3*ThreeWay.ham (ids q) x y :=
  wideHamming (G:=net cs q) (x:=x) (y:=y) (sound q h) (base_bound cs q) (ends_apart cs q) a b

theorem short_iff (h : SAT.Three cs) {x : Fin q → Bool} (a : Shows cs x A) :
    Within (sideN cs q) A (budgetK cs q) ↔ Accept cs x :=
  (triple_code q h).cut a

theorem enough (h : SAT.Three cs) (a : Completion cs q A) :
    Within (sideN cs q) A (budgetK cs q+2) :=
  (triple_code q h).certified (completed h (Choice.off _)) (completed h (Choice.on _)) A a

theorem hits (h : SAT.Three cs) {x : Fin q → Bool} (a : Shows cs x A) (u : Accept cs x) :
    Exact (sideN cs q) A (budgetK cs q) :=
  prints ((triple_code q h).perm x) a ((triple_code q h).yes x u)

theorem misses (h : SAT.Three cs) {x : Fin q → Bool} (a : Shows cs x A) (u : ¬Accept cs x) :
    Exact (sideN cs q) A (budgetK cs q+2) :=
  prints ((triple_code q h).perm x) a ((triple_code q h).no x u)

theorem worst_gap (q : Nat) (h : SAT.Three cs) :
    let value := Value (sideN cs q) (table cs q (Choice.off _)) (table cs q (Choice.on _))
    ((∀ x : Fin q → Bool, Accept cs x) ∧ value (budgetK cs q)) ∨
      ((∃ x : Fin q → Bool, ¬ Accept cs x) ∧ value (budgetK cs q+2)) :=
  (triple_code q h).values (completed h (Choice.off _)) (completed h (Choice.on _))

#print axioms isometry
#print axioms available
#print axioms hits
#print axioms misses
#print axioms worst_gap
end LoopLock.Quant

