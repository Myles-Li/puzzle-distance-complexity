-- SPDX-License-Identifier: MIT
-- 无论只看到哪张原表，所有可能超预算的盘面到它的逐格距离恰好相同。
import TableCensus
import LoopQMHam

namespace LoopLock.Quant.Middle
open ThreeWay (differences ham)
open PuzzleLogic (Number)
variable {cs : SAT.Raw} {q d : Nat} {A B : Board}
set_option maxHeartbeats 900000

def size (cs : SAT.Raw) (q d : Nat) := sideN (wrap cs q d) (dim q d)
def cap (cs : SAT.Raw) (q d : Nat) := budgetK (wrap cs q d) (dim q d)
def view (cs : SAT.Raw) (q d : Nat) (b : Bool) :=
  table (wrap cs q d) (dim q d) (fun _ => b)
def outside (cs : SAT.Raw) (q d : Nat) (A : Board) :=
  Completion (wrap cs q d) (dim q d) A ∧ ¬Tables.Within (size cs q d) A (cap cs q d)

theorem decision (h : SAT.Three cs) (q : Nat) (hd : 1≤d) :
    Tables.Worst (size cs q d) (view cs q d false) (view cs q d true) (cap cs q d) ↔
      ∀ x : Guard.Word q, Accept cs x :=
  (universal (dim q d) (three h q d)).trans (forall_iff cs q hd)

theorem endpoints (h : SAT.Three cs) (hq : 1≤q) (hd : 1≤d) (b : Bool) :
    Tables.Exact (size cs q d) (view cs q d b) (cap cs q d) :=
  hits (three h q d) (completed (three h q d) (fun _ => b)) (endpoint cs hq hd b)

theorem decode (h : SAT.Three cs) (a : outside cs q d A) :
    ∃ y : Guard.Word (dim q d), Shows (wrap cs q d) y A ∧ ¬Accept (wrap cs q d) y := by
  have w := three h q d
  obtain ⟨y,s⟩ := (available _ w).mp a.1
  exact ⟨y,s,mt (short_iff w s).mpr a.2⟩

theorem center (h : SAT.Three cs) (hd : 1≤d) (a : outside cs q d A) (b : Bool) :
    differences (size cs q d) A (view cs q d b) = 3*(d*q) := by
  obtain ⟨y,s,f⟩ := decode h a
  have w := three h q d
  exact (isometry w s (completed w (fun _ => b))).trans (congrArg (fun m => 3*m) (bad_center hd f b))

theorem distance (h : SAT.Three cs) (hd : 1≤d) (a : outside cs q d A)
    (b : outside cs q d B) (ne : ¬Choice.Agrees (size cs q d) A B) :
    6*d ≤ differences (size cs q d) A B := by
  obtain ⟨x,s,u⟩ := decode h a
  obtain ⟨y,t,v⟩ := decode h b
  have w := three h q d
  have diff : x≠y := by
    intro e; subst y; exact ne (same_print w s t)
  have z := bad_separated hd u v diff
  rw [size,isometry w s t]
  omega

#print axioms decision
#print axioms endpoints
#print axioms center
#print axioms distance
end LoopLock.Quant.Middle

