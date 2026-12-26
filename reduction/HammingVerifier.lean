-- SPDX-License-Identifier: MIT
import HammingPhysical

/-! 实际的有限盘路径核验及一组保守的操作计数。盘由输入表和交换栈表示。
    每层追踪交换位置计一，原表读取计一。每步空格与相邻性测试合计二。
    终局每格身份比较计一，再计一次空格位置检查。不使用外部可达性算法。 -/
namespace PuzzleLogic
open Physical TileCharge
variable {n : Nat} {α : Type}

def indices : (n : Nat) → List (Fin n)
  | 0 => []
  | k+1 => 0 :: (indices k).map Fin.succ

@[simp] theorem indices_length (n : Nat) : (indices n).length=n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [indices,ih]

@[simp] theorem in_indices (i : Fin n) : i∈indices n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    apply Fin.cases (motive:=fun i => i∈indices (k+1))
    · simp [indices]
    intro j
    exact List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨j,ih j,rfl⟩))

def locations (n : Nat) : List (Pos n) :=
  (indices n).bind (fun i => (indices n).map (fun j => (i,j)))

@[simp] theorem in_locations (p : Pos n) : p∈locations n := by
  rw [locations,inBind]
  exact ⟨p.1,in_indices _,List.mem_map.mpr ⟨p.2,in_indices _,rfl⟩⟩

theorem bindSize {δ : Type} (l : List α) (f : α → List δ) (m : Nat)
    (cf : ∀ x, (f x).length=m) : (l.bind f).length=l.length*m := by
  induction l with
  | nil => simp
  | cons x l ih =>
    change (f x ++ l.bind f).length=(l.length+1)*m
    rw [List.length_append,cf,ih,Nat.succ_mul,Nat.add_comm]

@[simp] theorem positions (n : Nat) : (locations n).length=n*n := by
  rw [locations,bindSize _ _ n (fun _ => by simp),indices_length]

-- 全数扫描，每个分支的代价都计入总和，避免短路语义不同引起歧义。
abbrev Answer := Bool × Nat

def scanAll (f : α → Answer) : List α → Answer
  | [] => (true,0)
  | x::xs =>
    let first := f x
    let rest := scanAll f xs
    (first.1 && rest.1,first.2+rest.2)

def scanSome (f : α → Answer) : List α → Answer
  | [] => (false,0)
  | x::xs =>
    let first := f x
    let rest := scanSome f xs
    (first.1 || rest.1,first.2+rest.2)

theorem scanAll_truth (f : α → Answer) (l : List α) :
    (scanAll f l).1=true ↔ ∀ x, x∈l → (f x).1=true := by
  induction l with
  | nil => simp [scanAll]
  | cons x l ih => simp [scanAll,ih]

theorem scanSome_truth (f : α → Answer) (l : List α) :
    (scanSome f l).1=true ↔ ∃ x, x∈l ∧ (f x).1=true := by
  induction l with
  | nil => simp [scanSome]
  | cons x l ih => simp [scanSome,ih]

theorem scanAll_charge (f : α → Answer) (l : List α) (t : Nat)
    (b : ∀ x, (f x).2≤t) : (scanAll f l).2≤l.length*t := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (b x) ih

theorem scanSome_charge (f : α → Answer) (l : List α) (t : Nat)
    (b : ∀ x, (f x).2≤t) : (scanSome f l).2≤l.length*t := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (b x) ih

abbrev LogSwaps (n : Nat) := List (Pos n × Pos n)

def readLog (A : Board n) : LogSwaps n → Pos n → Pos n × Nat
  | [],i => (A i,1)
  | (p,q)::h,i =>
    let old := readLog A h (trade id p q i)
    (old.1,old.2+1)

def table (A : Board n) (h : LogSwaps n) : Board n := fun i => (readLog A h i).1

@[simp] theorem table_nil (A : Board n) : table A []=A := rfl

theorem table_cons (A : Board n) (h : LogSwaps n) (p q : Pos n) :
    table A ((p,q)::h)=trade (table A h) p q := by
  funext i
  rw [mappedSwap (table A h)]
  rfl

@[simp] theorem readLog_charge (A : Board n) (h : LogSwaps n) (i : Pos n) :
    (readLog A h i).2=h.length+1 := by
  induction h generalizing i with
  | nil => rfl
  | cons e h ih => simp [readLog,ih]

def adjacent (p q : Pos n) : Bool := by
  exact @decide (Adj (emb p) (emb q)) (by unfold Adj; infer_instance)

theorem adjacent_iff (p q : Pos n) : adjacent p q=true ↔ Adj (emb p) (emb q) := by
  simp [adjacent]

def finishTest (A : Board n) (h : LogSwaps n) (i : Pos n) : Answer :=
  let x := readLog A h i
  (decide (x.1=i),x.2+1)

theorem final_iff (A : Board n) (h : LogSwaps n) :
    (scanAll (finishTest A h) (locations n)).1=true ↔ table A h=id := by
  rw [scanAll_truth]
  simp [finishTest]
  exact ⟨fun t => funext t,fun e i => congrFun e i⟩

def runCheck (β : Pos n) (A : Board n) :
    LogSwaps n → Pos n → List (Pos n) → Answer
  | h,p,[] =>
    let all := scanAll (finishTest A h) (locations n)
    (decide (p=β) && all.1,all.2+1)
  | h,p,q::qs =>
    let label := readLog A h p
    let later := runCheck β A ((p,q)::h) q qs
    (decide (label.1=β) && adjacent p q && later.1,label.2+2+later.2)

theorem runCheck_iff (β : Pos n) (A : Board n) (h : LogSwaps n) (p : Pos n)
    (qs : List (Pos n)) :
    (runCheck β A h p qs).1=true ↔ Walk β (table A h) p qs id β := by
  induction qs generalizing h p with
  | nil =>
    simp only [runCheck,Bool.and_eq_true,decide_eq_true_eq,final_iff]
    constructor
    · rintro ⟨rfl,e⟩
      rw [e]
      exact .stop rfl
    intro w
    generalize table A h=B at w ⊢
    cases w
    exact ⟨rfl,rfl⟩
  | cons q qs ih =>
    simp only [runCheck,Bool.and_eq_true,decide_eq_true_eq,adjacent_iff,ih,table_cons]
    constructor
    · rintro ⟨⟨blank,e⟩,next⟩
      exact .step blank e next
    intro w
    cases w with
    | step blank e next => exact ⟨⟨blank,e⟩,next⟩

theorem runCheck_charge (β : Pos n) (A : Board n) (h : LogSwaps n) (p : Pos n)
    (qs : List (Pos n)) :
    (runCheck β A h p qs).2 ≤ (qs.length+n*n+1)*(qs.length+h.length+3) := by
  induction qs generalizing h p with
  | nil =>
    have test := scanAll_charge (finishTest A h) (locations n) (h.length+3)
      (by intro i; simp [finishTest]; omega)
    rw [positions] at test
    simp only [runCheck,List.length_nil,Nat.zero_add,Nat.succ_mul]
    omega
  | cons q qs ih =>
    have tail := ih ((p,q)::h) q
    simp only [List.length_cons,Nat.succ_eq_add_one] at tail
    simp only [runCheck,readLog_charge,List.length_cons]
    rw [show qs.length+1+n*n+1=(qs.length+n*n+1)+1 by omega,
        show qs.length+1+h.length+3=qs.length+(h.length+1)+3 by omega,Nat.succ_mul]
    omega

def checkBoard (β : Pos n) (A : Board n) (qs : List (Pos n)) : Answer :=
  scanSome (fun p => runCheck β A [] p qs) (locations n)

theorem checkBoard_iff (β : Pos n) (A : Board n) (qs : List (Pos n)) :
    (checkBoard β A qs).1=true ↔ (ordinary β).valid A qs := by
  simp [checkBoard,scanSome_truth,runCheck_iff,ordinary]

theorem checkBoard_charge (β : Pos n) (A : Board n) (qs : List (Pos n)) :
    (checkBoard β A qs).2 ≤ n*n*((qs.length+n*n+1)*(qs.length+3)) := by
  rw [←positions n]
  apply scanSome_charge
  intro p
  rw [positions]
  exact runCheck_charge _ _ [] p _

theorem gameLeaf {L K : Nat} (β : Pos n) (A : Board n) (cap : Cap (ordinary β) L) :
    scanBounded (locations n) (min K L) (fun qs => (checkBoard β A qs).1)=true ↔
      Within (ordinary β) A K :=
  boundedCorrect A cap (fun _ => rfl) (locations n) in_locations _ (checkBoard_iff β A)

#print axioms positions
#print axioms table_cons
#print axioms runCheck_iff
#print axioms checkBoard_iff
#print axioms checkBoard_charge
#print axioms gameLeaf
end PuzzleLogic
