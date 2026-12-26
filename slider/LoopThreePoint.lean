-- SPDX-License-Identifier: MIT
import LoopChoices

/-!
每位的三个标签按「共同前驱、零分支、一分支」记为 a,b,d。
三张座位为 b、下一列汇合点、d。令两个分支依次取 0、1，
按这三个座位查得的标签由 (a,b,d) 循环变为 (b,d,a)。
-/
namespace LoopLock.ThreeWay
open Choice
variable {I : Type}

inductive Slot where
  | a | b | d
  deriving DecidableEq

def spin : Slot → Slot
  | .a => .b
  | .b => .d
  | .d => .a

def order (bit : Bool) (s : Slot) : Slot := if bit then spin s else s

theorem spin_triple (s : Slot) : spin (spin (spin s))=s := by cases s <;> rfl
theorem spin_moves (s : Slot) : spin s≠s := by cases s <;> decide

theorem order_bit (a b : Bool) (s : Slot) : order a s=order b s ↔ a=b := by
  cases a <;> cases b <;> cases s <;> decide

theorem order_undo (bit : Bool) (s : Slot) :
    order bit (order bit (order bit s))=s := by
  cases bit <;> cases s <;> rfl

def label (n : Int) (ρ c : I → Int) (x : (I → Bool) → Int → Int → Int)
    (i : I) : Slot → Cell
  | .a => lane n (x (off I)) (ρ i) (c i-1)
  | .b => lane n (x (off I)) (ρ i) (c i)
  | .d => lane n (x (on I)) (ρ i) (c i)

def seat (n : Int) (ρ c : I → Int) (x : (I → Bool) → Int → Int → Int)
    (i : I) : Slot → Cell
  | .a => lane n (x (off I)) (ρ i) (c i)
  | .b => lane n (x (off I)) (ρ i) (c i+1)
  | .d => lane n (x (on I)) (ρ i) (c i)

theorem label_lane (n : Int) (ρ c : I → Int) (x : (I → Bool) → Int → Int → Int)
    (i : I) (s : Slot) : ∃ w d, label n ρ c x i s=lane n (x w) (ρ i) d := by
  cases s
  · exact ⟨off I,c i-1,rfl⟩
  · exact ⟨off I,c i,rfl⟩
  exact ⟨on I,c i,rfl⟩

end LoopLock.ThreeWay
