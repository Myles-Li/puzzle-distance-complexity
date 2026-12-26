-- SPDX-License-Identifier: MIT
-- 真正计数的对象是有限数组，盘外扩展不会夸大数量。
import UncertainMetric
import LoopOddBound

namespace LoopLock.Quant
open Tables Choice Family.Net
variable {cs : SAT.Raw} {q : Nat} {A B : Board}

open Odd PuzzleLogic SwitchCost

def drawn (cs : SAT.Raw) (q : Nat) (x : Fin q → Bool) :=
  printTable (sideN cs q) (table cs q x)

theorem visible (h : SAT.Three cs) {x : Fin q → Bool} (a : Shows cs x A) :
    printTable (sideN cs q) A=drawn cs q x :=
  print_eq.mpr (same_print h a (completed h x))

theorem pure (h : SAT.Three cs) {x y : Fin q → Bool}
    (e : drawn cs q x=drawn cs q y) : x=y := by
  have g := completed h x
  have f := completed h y
  have r : Agrees (sideN cs q) (table cs q x) (table cs q y) := print_eq.mp e
  apply alone h g
  refine ⟨g.1,?_⟩
  intro p hp
  exact (r _ (((triple_code q h).perm y).valid _ hp)).trans (f.2 _ hp)

theorem possible (h : SAT.Three cs) (a : Completion cs q A) :
    Possible (sideN cs q) A := by
  obtain ⟨x,t⟩ := (available q h).mp a
  obtain ⟨w,_,z,_⟩ := enough h a
  have p := (triple_code q h).perm x
  exact ⟨_,undo w,p,t,((run_iff p t w).mp z).reach p⟩

def printed (cs : SAT.Raw) (q : Nat) :=
  Completions (sideN cs q) (table cs q (Choice.off _)) (table cs q (Choice.on _))

theorem cube (q : Nat) (h : SAT.Three cs) : Cube (drawn cs q) (printed cs q) := by
  refine ⟨fun _ _ => pure h,?_,?_⟩
  · intro x
    exact ⟨_,found h (completed h x),rfl⟩
  rintro w ⟨A,m,rfl⟩
  obtain ⟨x,s⟩ := (available q h).mp m
  exact ⟨x,(visible h s).symm⟩

theorem census (q : Nat) (h : SAT.Three cs) : Number (printed cs q) (2^q) :=
  (cube q h).countAll

theorem optimal (q : Nat) (h : SAT.Three cs)
    {n : Int} {U V : Board} (pos : 0<n) (odd : n%2=1) (u : BoardPerm n U)
    (v : BoardPerm n V) (free : ∀ T, Both n U V T → Possible n T)
    (many : Number (Completions n U V) (2^q)) :
    ThreeWay.differences (sideN cs q) (table cs q (Choice.off _)) (table cs q (Choice.on _))
      ≤ ThreeWay.differences n U V := by
  rw [sideN,support q h]
  exact minimum pos odd u v free many

-- 输入只有有限标签序列。盘外值不能参与判定或作为额外的计数见证。
def pass (n k : Int) (w : List Cell) :=
  ∃ B, printTable n B=w ∧ Tables.Within n B k

theorem pass_iff {n k : Int} {A : Board} :
    pass n k (printTable n A) ↔ Tables.Within n A k := by
  constructor
  · rintro ⟨B,d,w,v,r,t⟩
    exact ⟨w,v,fun i hi => (r i hi).trans (print_eq.mp d i hi),t⟩
  exact fun h => ⟨_,rfl,h⟩

theorem accepted (q : Nat) (h : SAT.Three cs) (m : Nat) :
    Number (fun l => printed cs q l ∧ pass (sideN cs q) (budgetK cs q) l) m ↔
      Number (Accept (q:=q) cs) m := by
  apply (cube q h).parsimonious
  intro x
  exact pass_iff.trans (short_iff h (completed h x))

theorem rejected (q : Nat) (h : SAT.Three cs) (m : Nat) :
    Number (fun l => printed cs q l ∧ ¬pass (sideN cs q) (budgetK cs q) l) m ↔
      Number (fun x : Fin q → Bool => ¬Accept cs x) m := by
  apply (cube q h).parsimonious
  intro x
  exact not_congr (pass_iff.trans (short_iff h (completed h x)))

#print axioms census
#print axioms optimal
#print axioms accepted
#print axioms rejected
end LoopLock.Quant

