/-
SPDX-License-Identifier: MIT
空格从左上角只向右或向下走。每一步都留下可读的信息。
给定原盘，最后哪块牌来到原空格处就揭示第一步，余下各步递归读出。
-/
import EscapeCode
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
open Geo.Basin.Exit
namespace Geo.Basin.Breadth
set_option maxHeartbeats 1350000
variable {n k l r : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}

def nextAt (v : XY) (j : Nat) := if j%2=0 then Mark.east v else Mark.south v
def step (x : Normal n) (j : Nat) := Belt.next x (nextAt x.2 j)

def word : Nat → Nat → Normal n → Normal n
  | 0, _, x => x
  | d+1, j, x => word d (j/2) (step x j)

def room (n k : Nat) (a : XY) := a.1+(k:Int)≤n ∧ a.2+(k:Int)≤n
def level (a : XY) := a.1+a.2

theorem one (a : XY) (j : Nat) : level (nextAt a j)=level a+1 := by
  unfold nextAt
  split <;> simp only [level,Mark.east,Mark.south] <;> omega

theorem legal (ok : Filled n x) (fits : room n (k+1) x.2) (j : Nat) :
    RealEdge n x (step x j) ∧ Filled n (step x j) ∧ room n k (step x j).2 := by
  have good := ok.1.blank
  have ready : InBoard n (nextAt x.2 j) ∧ Adj x.2 (nextAt x.2 j) ∧ room n k (nextAt x.2 j) := by
    unfold nextAt
    split <;> simp [InBoard,room,Adj,Mark.east,Mark.south] at * <;> omega
  have s : Belt.Solid n x := ok
  have h := s.take ready.1 ready.2.1
  exact ⟨h.1,h.2,ready.2.2⟩

theorem written (ok : Filled n x) (fits : room n k x.2) (j : Nat) :
    Walk (RealEdge n) x k (word k j x) := by
  induction k generalizing x j with
  | zero => exact .root
  | succ k ih =>
    obtain ⟨edge,good,more⟩ := legal ok fits j
    exact Walk.cons edge (ih good more _)

theorem fixed (k j : Nat) (h : level (x.1 i)≤level x.2) : (word k j x).1 i=x.1 i := by
  induction k generalizing x j with
  | zero => rfl
  | succ k ih =>
    have rise := one x.2 j
    have ne : x.1 i≠nextAt x.2 j := by intro e;rw [e] at h;omega
    have here : (step x j).1 i=x.1 i := by simp [step,Belt.next,scatter,ne]
    have still : level ((step x j).1 i)≤level (step x j).2 := by
      rw [here]
      change _≤level (nextAt x.2 j)
      omega
    rw [word,ih _ still,here]

theorem first (k j : Nat) (sample : x.1 i=Mark.east x.2) :
    (word (k+1) j x).1 i=if j%2=0 then x.2 else x.1 i := by
  have other : Mark.east x.2≠Mark.south x.2 := by simp [Mark.east,Mark.south];omega
  have new : (step x j).1 i=if j%2=0 then x.2 else x.1 i := by
    by_cases e : j%2=0 <;> simp [step,Belt.next,scatter,nextAt,e,sample,other]
  have small : level ((step x j).1 i)≤level (step x j).2 := by
    rw [new]
    change _≤level (nextAt x.2 j)
    rw [one,sample]
    split <;> simp only [level,Mark.east] <;> omega
  rw [word,fixed _ _ small,new]

theorem word_inj (ok : Filled n x) (fits : room n k x.2) (lo : l<2^k) (hi : r<2^k)
    (eq : word k l x=word k r x) : l=r := by
  induction k generalizing x l r with
  | zero => simp only [Nat.pow_zero] at lo hi; omega
  | succ k ih =>
    have good := ok.1.blank
    have spot : InBoard n (Mark.east x.2) := by simp only [InBoard,room,Mark.east] at *; omega
    have off : Mark.east x.2≠x.2 := by
      intro same
      have := congrArg Prod.snd same
      simp [Mark.east] at this
      omega
    obtain ⟨i,sample⟩ := ok.2 _ spot off
    have ne := ok.1.apart i
    have read := (first k l sample).symm.trans
      ((congrArg (fun z : Normal n => z.1 i) eq).trans (first k r sample))
    have bit : l%2=r%2 := by split at read <;> split at read <;> first | omega | contradiction | exact False.elim (ne read.symm)
    have same : step x l=step x r := by simp [step,nextAt,bit]
    rw [word,word,same] at eq
    rw [Nat.pow_succ,Nat.mul_comm] at lo hi
    have act := legal ok fits r
    exact Belt.recover bit (ih act.2.1 act.2.2 (Belt.pieces (by decide) lo)
      (Belt.pieces (by decide) hi) eq)

#print axioms written
#print axioms word_inj
end Geo.Basin.Breadth
