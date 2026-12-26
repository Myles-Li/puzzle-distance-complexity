-- SPDX-License-Identifier: MIT
-- 核验给定的逐格记录表。每次在原表上顺序查找的每一项都单独计费。
import TileSAT
namespace TileNet.Replay
open Physical TileCharge PuzzleLogic TileNet.Frame
variable {n : Nat}
abbrev Cells (n : Nat) := List (Pos n × Pos n)

def base (p : Pos n) : Cells n → Pos n × Nat
  | [] => (p,1)
  | (q,v)::t => if q=p then (v,1) else
    let tail := base p t
    (tail.1,tail.2+1)

theorem base_spec (p : Pos n) (t : Cells n) :
    (base p t).1=Record.readAt p t ∧ (base p t).2≤t.length+1 := by
  induction t with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons h t ih =>
    cases h
    simp only [base,Record.readAt,List.length_cons]
    split
    · exact ⟨rfl,by omega⟩
    exact ⟨ih.1,by omega⟩

def look (t : Cells n) : LogSwaps n → Pos n → Pos n × Nat
  | [],p => base p t
  | (p,q)::h,i =>
    let z := look t h (trade id p q i)
    (z.1,z.2+1)

def board (t : Cells n) : Board n := fun p => Record.readAt p t

theorem look_spec (t : Cells n) (h : LogSwaps n) (p : Pos n) :
    (look t h p).1=(readLog (board t) h p).1 ∧ (look t h p).2≤h.length+t.length+1 := by
  induction h generalizing p with
  | nil => simpa only [look,readLog,List.length_nil,Nat.zero_add,board] using base_spec p t
  | cons e h ih =>
    obtain ⟨a,b⟩ := e
    obtain ⟨val,len⟩ := ih (trade id a b p)
    simp only [look,readLog,List.length_cons]
    exact ⟨val,by omega⟩

def last (t : Cells n) (h : LogSwaps n) (p : Pos n) : Answer :=
  let z := look t h p
  (decide (z.1=p),z.2+1)

theorem last_ok (t : Cells n) (h : LogSwaps n) :
    (scanAll (last t h) (locations n)).1=true ↔ table (board t) h=id := by
  rw [← final_iff,scanAll_truth,scanAll_truth]
  simp only [last,finishTest,(look_spec _ _ _).1]

def run (β : Pos n) (t : Cells n) : LogSwaps n → Pos n → List (Pos n) → Answer
  | h,p,[] =>
    let finish := scanAll (last t h) (locations n)
    (decide (p=β) && finish.1,finish.2+1)
  | h,p,q::w =>
    let here := look t h p
    let rest := run β t ((p,q)::h) q w
    (decide (here.1=β) && adjacent p q && rest.1,here.2+2+rest.2)

theorem run_ok (β : Pos n) (t : Cells n) (h : LogSwaps n) (p : Pos n) (w : List (Pos n)) :
    (run β t h p w).1=true ↔ Walk β (table (board t) h) p w id β := by
  rw [← runCheck_iff]
  induction w generalizing h p with
  | nil => simp only [run,runCheck,Bool.and_eq_true,last_ok,final_iff]
  | cons q w ih =>
    simp only [run,runCheck,Bool.and_eq_true,ih,(look_spec t h p).1]

theorem charge (β : Pos n) (t : Cells n) (h : LogSwaps n) (p : Pos n) (w : List (Pos n)) :
    (run β t h p w).2≤(w.length+n*n+1)*(w.length+h.length+t.length+3) := by
  induction w generalizing h p with
  | nil =>
    have fin := scanAll_charge (last t h) (locations n) (h.length+t.length+3)
      (by intro i; have s := (look_spec t h i).2; simp only [last]; omega)
    rw [positions] at fin
    simp only [run,List.length_nil,Nat.zero_add,Nat.succ_mul]
    omega
  | cons q w ih =>
    have rest := ih ((p,q)::h) q
    have now := (look_spec t h p).2
    simp only [List.length_cons,Nat.succ_eq_add_one] at rest
    simp only [run,List.length_cons]
    rw [show w.length+1+n*n+1=(w.length+n*n+1)+1 by omega,
      show w.length+1+h.length+t.length+3=w.length+(h.length+1)+t.length+3 by omega,Nat.succ_mul]
    omega

#print axioms run_ok
#print axioms charge
end TileNet.Replay


