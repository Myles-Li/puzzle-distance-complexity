-- SPDX-License-Identifier: MIT
import HammingDAG

/-! 轮流选择的实际深度优先判定。每次组合先算一侧，暂存其布尔值，再算另一侧。
    Peak.peak 只记嵌套选择栈的最大活跃层数，不记总时间或运行时分配的字节。 -/
namespace PuzzleLogic
open SwitchCost Form Physical
variable {A : Type} {n s K L h : Nat}

structure Peak where
  value : Bool
  peak : Nat

def combine (f : Bool → Bool → Bool) (p q : Peak) : Peak :=
  ⟨f p.value q.value,max p.peak q.peak+1⟩

def anyBranch (f : A → Peak) : List A → Peak
  | [] => ⟨false,0⟩
  | a::l => combine (· || ·) (f a) (anyBranch f l)

theorem anyBranch_value (f : A → Peak) (l : List A) :
    (anyBranch f l).value=l.any (fun a => (f a).value) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [anyBranch,combine,ih]

theorem anyBranch_peak (f : A → Peak) (l : List A) (b : ∀ x, (f x).peak≤h) :
    (anyBranch f l).peak≤h+l.length := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    have := b a
    simp only [anyBranch,combine,List.length_cons]
    omega

def stream (letters : List A) : Nat → (List A → Peak) → Peak
  | 0,check => check []
  | k+1,check =>
    combine (· || ·) (check [])
      (anyBranch (fun a => stream letters k (fun w => check (a::w))) letters)

theorem stream_value (letters : List A) (k : Nat) (check : List A → Peak) :
    (stream letters k check).value=scanBounded letters k (fun w => (check w).value) := by
  induction k generalizing check with
  | zero => rfl
  | succ k ih =>
    simp only [stream,combine,scanBounded,anyBranch_value,ih]

theorem stream_peak (letters : List A) (k : Nat) (check : List A → Peak)
    (b : ∀ w, w.length≤k → (check w).peak≤h) :
    (stream letters k check).peak≤h+(letters.length+1)*k := by
  induction k generalizing check with
  | zero => exact b [] (Nat.zero_le _)
  | succ k ih =>
    have u := b [] (Nat.zero_le _)
    have v := anyBranch_peak (fun a => stream letters k (fun w => check (a::w))) letters
      (fun a => ih _ (fun w t => b (a::w) (Nat.succ_le_succ t)))
    rw [stream,Nat.mul_succ]
    change max (check []).peak _ + 1 ≤ _
    have good := Nat.max_le.mpr ⟨(show (check []).peak≤h+(letters.length+1)*k+letters.length
      from Nat.le_trans u (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))),v⟩
    exact Nat.le_trans (Nat.succ_le_succ good) (by omega)

def play : (s : Nat) → (Bits s → Bits s → Peak) → Peak
  | 0,test => test (zeros 0) (zeros 0)
  | n+1,test =>
    let branch := fun a b => play n (fun x y => test (pushVec a x) (pushVec b y))
    combine (· || ·)
      (combine (· && ·) (branch false false) (branch false true))
      (combine (· && ·) (branch true false) (branch true true))

theorem play_value (s : Nat) (test : Bits s → Bits s → Peak) :
    (play s test).value=true ↔ alternating s (fun x y => (test x y).value=true) := by
  induction s with
  | zero => rfl
  | succ n ih =>
    simp only [play,combine,Bool.or_eq_true,Bool.and_eq_true,ih,alternating,some_bool,every_bool]

theorem play_peak (s : Nat) (test : Bits s → Bits s → Peak)
    (b : ∀ x y, (test x y).peak≤h) : (play s test).peak≤h+2*s := by
  induction s with
  | zero => exact b _ _
  | succ n ih =>
    have all (p q : Bool) := ih (fun x y => test (pushVec p x) (pushVec q y))
      (fun _ _ => b _ _)
    have ff := all false false
    have ft := all false true
    have tf := all true false
    have tt := all true true
    simp only [play,combine]
    omega

def endTest (β : Pos n) (A : Board n) (K L : Nat) : Peak :=
  stream (locations n) (min K L) (fun w => ⟨(checkBoard β A w).1,0⟩)

theorem endTest_value (β : Pos n) (A : Board n) (K : Nat) (cap : Cap (ordinary β) L) :
    (endTest β A K L).value=true ↔ Within (ordinary β) A K := by
  rw [endTest,stream_value]
  exact gameLeaf β A cap

def solveGame (β : Pos n) (K L : Nat) (b : Bits s → Bits s → Board n) : Peak :=
  play s (fun x y => endTest β (b x y) K L)

theorem solve_value (β : Pos n) (K : Nat) (b : Bits s → Bits s → Board n)
    (cap : Cap (ordinary β) L) :
    (solveGame β K L b).value=true ↔ alternating s (fun x y => Within (ordinary β) (b x y) K) := by
  rw [solveGame,play_value]
  apply alternating_congr
  exact fun x y => endTest_value β _ K cap

theorem solve_peak (β : Pos n) (K L : Nat) (b : Bits s → Bits s → Board n) :
    (solveGame β K L b).peak≤(n*n+1)*L+2*s := by
  apply play_peak
  intro x y
  have h := stream_peak (h:=0) (locations n) (min K L)
    (fun w => ⟨(checkBoard β (b x y) w).1,0⟩) (fun _ _ => Nat.zero_le _)
  rw [positions,Nat.zero_add] at h
  exact Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.min_le_right _ _))

theorem Builder.gameRun (bld : Builder) (turn : Bits s) (f : Form (Fin s)) :
    let d := bld.output (gameNet turn f)
    let b := fun x y : Bits s => d.board (cmd (cat x y))
    ((solveGame d.blank d.base L b).peak ≤ (d.side*d.side+1)*L+2*s) ∧
    (Cap d.rule L → ((solveGame d.blank d.base L b).value=true ↔ quantified turn (sat f))) := by
  intro d b
  exact ⟨solve_peak _ _ _ _,fun cap => (solve_value _ _ _ cap).trans (bld.game turn f)⟩

#print axioms stream_peak
#print axioms play_peak
#print axioms solve_value
#print axioms solve_peak
#print axioms Builder.gameRun
end PuzzleLogic
