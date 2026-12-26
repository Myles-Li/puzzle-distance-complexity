-- 有限自适应 3-SAT 查询树。无需引用额外的比较问题完全性定理。
import LoopDisjunction
namespace LoopLock.Query
open LoopLock.Compare LoopLock.SumGraph
open LoopLock.SAT (Raw Three RawSat)

inductive Tree (α : Type) where
  | leaf (v : α)
  | ask (q : Raw) (no yes : Tree α)

open Tree
variable {α : Type}

-- 收集所有输出，先列肯定分支，这样不可满足数恰是从零开始的下标。
def outputs : Tree α → List α
  | leaf v => [v]
  | ask _ no yes => outputs yes ++ outputs no

open Classical in
noncomputable def answer : Tree α → α
  | leaf v => v
  | ask q no yes => if RawSat q then answer yes else answer no

open Classical in
noncomputable def position : Tree α → Nat
  | leaf _ => 0
  | ask q no yes => if RawSat q then position yes else (outputs yes).length + position no

def compile (accept : α → Bool) : Tree α → List Raw
  | leaf v => [if accept v then [] else [[]]]
  | ask q no yes => (compile accept no).map (disj q) ++ (compile accept yes).map (pair q)

theorem compile_length (accept : α → Bool) (t : Tree α) :
    (compile accept t).length=(outputs t).length := by
  induction t with
  | leaf => rfl
  | ask q no yes a b =>
    simp only [compile,outputs,List.length_append,List.length_map,a,b]
    omega

theorem get_left {i : Nat} {v : α} {xs : List α} (a : xs.get? i=some v) (ys : List α) :
    (xs++ys).get? i=some v := by
  induction xs generalizing i with
  | nil => cases i <;> cases a
  | cons x xs ih =>
    cases i with
    | zero => exact a
    | succ i => exact ih a

theorem get_right (xs ys : List α) (i : Nat) :
    (xs++ys).get? (xs.length+i)=ys.get? i := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons,Nat.succ_add,List.cons_append]
    exact ih

theorem route_output (t : Tree α) : (outputs t).get? (position t)=some (answer t) := by
  induction t with
  | leaf => rfl
  | ask q no yes a b =>
    rw [outputs,position,answer]
    split
    · exact get_left b _
    · rw [get_right]; exact a

theorem uCat (xs ys : List Raw) : uCount (xs++ys)=uCount xs+uCount ys := by
  induction xs with
  | nil => simp [uCount]
  | cons cs xs ih => rw [List.cons_append,uCount,uCount,ih,Nat.add_assoc]

open Classical in
theorem uDisj (q : Raw) (xs : List Raw) :
    uCount (xs.map (disj q))=if RawSat q then 0 else uCount xs := by
  induction xs with
  | nil => simp [uCount]
  | cons cs xs ih =>
    rw [List.map_cons,uCount,ih,uCount,bad,bad]
    by_cases h : RawSat q
    · simp [disj_sat,h]
    · simp [disj_sat,h]

open Classical in
theorem uPair (q : Raw) (xs : List Raw) :
    uCount (xs.map (pair q))=if RawSat q then uCount xs else xs.length := by
  induction xs with
  | nil => simp [uCount]
  | cons cs xs ih =>
    rw [List.map_cons,uCount,ih,uCount,bad,bad]
    by_cases h : RawSat q
    · simp [pair_sat,h]
    · simp [pair_sat,h]; omega

theorem impossible : ¬RawSat [[]] := by
  rintro ⟨f,h⟩
  obtain ⟨p,m,_⟩ := h [] (List.mem_cons_self _ _)
  simp at m

theorem taut : RawSat [] := ⟨fun _ => true,by simp⟩

theorem uCompile (accept : α → Bool) (t : Tree α) :
    uCount (compile accept t)=position t+(if accept (answer t) then 0 else 1) := by
  induction t with
  | leaf v =>
    cases e : accept v <;> simp [compile,uCount,bad,e,answer,position,taut,impossible]
  | ask q no yes a b =>
    rw [compile,uCat,uDisj,uPair,compile_length,position,answer]
    by_cases h : RawSat q
    · simp [h,b]
    · simp [h,a]
      omega

#print axioms route_output
#print axioms uCompile
end LoopLock.Query
