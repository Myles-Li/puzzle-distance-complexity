-- SPDX-License-Identifier: MIT
import LoopBoard

/-!
Loopover 双表的静态资料。Board 函数采用 LoopBoard 的统一类型。
puzzle 按原标签查去处，Table 按现格查标签，仅要求盘内各格相等。
-/
namespace LoopLock.Choice
variable {I : Type}

def off (I : Type) : I → Bool := fun _ => false
def on (I : Type) : I → Bool := fun _ => true

structure Spec (n : Int) (rows cols : List Int) (ρ c : I → Int)
    (x : (I → Bool) → Int → Int → Int) : Prop where
  large : 3 ≤ n
  layout : ∀ w, Layout n 1 rows cols (x w)
  cycle : ∀ w r, periodic n (x w r)
  perm : ∀ w, BoardPerm n (puzzle n rows (x w))
  owned : ∀ i, ρ i ∈ rows
  unique : ∀ i j, ρ i=ρ j → i=j
  places : ∀ i, 0 ≤ c i ∧ c i+1<n
  fixed : ∀ r, r ∈ rows → (∀ i, ρ i≠r) → ∀ w v, x w r=x v r
  localBit : ∀ i w v, w i=v i → x w (ρ i)=x v (ρ i)
  differs : ∀ i d, 0≤d → d<n →
    (x (off I) (ρ i) d≠x (on I) (ρ i) d ↔ d=c i ∨ d=c i+1)

/-- 两张表的候选必须本身是置换。 -/
def Both (n : Int) (P Q A : Board) :=
  BoardPerm n A ∧ ∀ p, inside n p → A p=P p ∨ A p=Q p

def Agrees (n : Int) (P Q : Board) :=
  ∀ p, inside n p → P p=Q p

/-- 标签 p 所在的格子 P p 中确实填了 p。 -/
def Table (n : Int) (P T : Board) :=
  BoardPerm n T ∧ ∀ p, inside n p → T (P p)=p

variable {n : Int} {rows cols : List Int} {ρ c : I → Int}
    {x : (I → Bool) → Int → Int → Int}

def Full (n : Int) (rows : List Int) (x : (I → Bool) → Int → Int → Int) :=
  ∀ A, Both n (puzzle n rows (x (off I))) (puzzle n rows (x (on I))) A ↔
    ∃ w, Agrees n A (puzzle n rows (x w))

def ExactTables (n : Int) (rows : List Int) (x : (I → Bool) → Int → Int → Int) :=
  ∀ U V, Table n (puzzle n rows (x (off I))) U → Table n (puzzle n rows (x (on I))) V →
    ∀ A, Both n U V A ↔ ∃ w, Table n (puzzle n rows (x w)) A

def Identifies (n : Int) (rows : List Int) (x : (I → Bool) → Int → Int → Int) :=
  ∀ w v, Agrees n (puzzle n rows (x w)) (puzzle n rows (x v)) → w=v

end LoopLock.Choice
