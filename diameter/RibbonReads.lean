-- SPDX-License-Identifier: MIT
-- 与 arrange 同步统计交口表访问次数。每轮逐个候选探测，选中时多查一次用于删除三管。
import RibbonWitness
namespace CutTree
open Junction
variable {g : Net} {u l r : Tubes} {v : Nat}

def tested (g : Net) (u : Tubes) : Tubes → Nat
  | [] => 0
  | v::vs => if hasOld u (g.legs v) then 1 else tested g u vs + 1

def visits (g : Net) : Nat → Tubes → Tubes → Nat
  | 0,_,_ => 0
  | n+1,u,l => tested g u l +
      match pull g u l with
      | none => 0
      | some (v,r) => visits g n (unvisited u (g.legs v)) r + 1

theorem tested_le (g : Net) (u l : Tubes) : tested g u l ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons v l ih =>
    rw [tested,List.length_cons]
    split <;> omega

theorem pull_short (h : pull g u l = some (v,r)) : r.length+1=l.length := by
  induction l generalizing r with
  | nil => contradiction
  | cons x l ih =>
    rw [pull] at h
    split at h
    · cases h; rfl
    split at h
    · contradiction
    rename_i y t ht
    cases h
    exact congrArg Nat.succ (ih ht)

theorem visits_bound (g : Net) {n : Nat} {u l : Tubes} (h : l.length=n) :
    2*visits g n u l ≤ n*(n+3) := by
  induction n generalizing u l with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have t := tested_le g u l
    have eq : (n+1)*(n+1+3) = n*(n+3) + 2*n + 4 := by
      rw [Nat.succ_mul,show n+1+3=n+3+1 by omega,Nat.mul_succ]
      omega
    rw [visits,eq]
    cases a : pull g u l with
    | none =>
      change 2*(tested g u l+0) ≤ _
      have hn : 0 ≤ n*(n+3) := Nat.zero_le _
      omega
    | some z =>
      obtain ⟨v,r⟩ := z
      have h := ih (u:=unvisited u (g.legs v)) (l:=r) (Nat.succ.inj ((pull_short a).trans h))
      change 2*(tested g u l + (visits g n (unvisited u (g.legs v)) r+1)) ≤ _
      omega

end CutTree
namespace DirectedTRVB
open Marked Cubic CutTree
variable {W : Type} [DecidableEq W]

def tableReads (e : Enum W) (d : Digraph W) (b i : Bool) (p : Link W → Bool) :=
  let l := (selection e (project p)).map (idHub e)
  visits (net e d b (fun _ => 0)) l.length (remaining e i) l

theorem reads_bound (e : Enum W) (d : Digraph W) (b i : Bool) (p : Link W → Bool) :
    2*tableReads e d b i p ≤ count e*(count e+3) := by
  unfold tableReads
  dsimp only
  rw [List.length_map,selection_len]
  exact visits_bound _ ((List.length_map _ _).trans (selection_len _ _))
end DirectedTRVB
#print axioms DirectedTRVB.reads_bound

