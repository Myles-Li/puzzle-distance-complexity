-- SPDX-License-Identifier: MIT
import HammingConstruct

/-! 为多数位给出线性行数、每行 m+1 格的可逆验证表。
    第 j 格为真当且仅当当前后缀中真位总数严格大于 j。
    中间格作为额外见证，因此把共享计算摊平为公式时不发生指数复制。 -/
namespace PuzzleLogic
open SwitchCost Form
variable {I : Type} {n m : Nat}

def predBit {α : Type} (top : α) (v : Fin (m+1) → α) : Fin (m+1) → α :=
  Fin.cases top (fun j => v j.castSucc)

def advance (b : Bool) (v : Bits (m+1)) : Bits (m+1) :=
  fun j => v j || (b && predBit true v j)

def thermometer (m c : Nat) : Bits (m+1) := unary (m+1) c

theorem advance_correct (b : Bool) (m c : Nat) :
    advance b (thermometer m c)=thermometer m (b.toNat+c) := by
  funext j
  apply Fin.cases (motive:=fun j => advance b (thermometer m c) j =
    thermometer m (b.toNat+c) j)
  · cases b <;> simp [advance,predBit,thermometer,unary] <;> omega
  intro i
  cases b <;> simp [advance,predBit,thermometer,unary]
  by_cases a : i.val<c
  · simp [a,show i.val+1<1+c by omega]
  simp [a,show ¬ i.val+1<c by omega,show ¬ i.val+1<1+c by omega]

abbrev Trace (n m : Nat) := Fin (n+1) → Bits (m+1)

def counter (m : Nat) : {n : Nat} → Bits n → Trace n m
  | 0,_ => fun _ => zeros (m+1)
  | _+1,x =>
    let prev := counter m (restVec x)
    pushVec (advance (x 0) (prev 0)) prev

theorem counter_correct (m : Nat) (x : Bits n) :
    counter m x 0=thermometer m (count x) := by
  induction n with
  | zero => funext i; simp [counter,zeros,thermometer,unary,count,total,Nat.not_lt_zero]
  | succ n ih =>
    simp only [counter,head_push,ih,advance_correct]
    rfl

theorem counter_majority (m : Nat) (x : Bits n) :
    counter m x 0 (Fin.last m)=decide (m<count x) := by
  rw [counter_correct]
  rfl

def prior (y : Fin (m+1) → I) : Fin (m+1) → Form I :=
  predBit (lit true) (fun i => atom (y i))

theorem prior_eval (e : I → Bool) (y : Fin (m+1) → I) (j : Fin (m+1)) :
    eval e (prior y j)=predBit true (fun i => e (y i)) j := by
  apply Fin.cases (motive:=fun j =>
    eval e (prior y j)=predBit true (fun i => e (y i)) j)
  · rfl
  intro i
  simp [prior,predBit]

theorem prior_size (y : Fin (m+1) → I) (j : Fin (m+1)) : (prior y j).size=1 := by
  apply Fin.cases (motive:=fun j => (prior y j).size=1)
  · rfl
  intro _
  simp [prior,predBit,size]

def nextTerm (x : I) (y : Fin (m+1) → I) (j : Fin (m+1)) : Form I :=
  either (atom (y j)) (yes (atom x) (prior y j))

theorem next_eval (e : I → Bool) (x : I) (y : Fin (m+1) → I) (j : Fin (m+1)) :
    eval e (nextTerm x y j)=advance (e x) (fun i => e (y i)) j := by
  simp [nextTerm,advance,prior_eval]

theorem next_size (x : I) (y : Fin (m+1) → I) (j : Fin (m+1)) :
    (nextTerm x y j).size=5 := by
  simp [nextTerm,either,yes,size,prior_size]

abbrev TraceLabels (I : Type) (n m : Nat) := Fin (n+1) → Fin (m+1) → I

def checkTrace (m : Nat) : {n : Nat} → (Fin n → I) → TraceLabels I n m → Form I
  | 0,_,y => each (fun j => equal (atom (y 0 j)) (lit false))
  | _+1,x,y => yes
      (each (fun j => equal (atom (y 0 j)) (nextTerm (x 0) (restVec y 0) j)))
      (checkTrace m (restVec x) (restVec y))

def observe (e : I → Bool) (y : TraceLabels I n m) : Trace n m := fun i j => e (y i j)

theorem checkTrace_iff (e : I → Bool) (x : Fin n → I) (y : TraceLabels I n m) :
    eval e (checkTrace m x y)=true ↔ observe e y=counter m (fun i => e (x i)) := by
  induction n with
  | zero =>
    simp only [checkTrace,each_eval,eval_equal,eval_atom,eval_lit,beq_iff_eq,counter]
    constructor
    · intro h
      funext i j
      have hi : i=0 := Fin.ext (by omega)
      subst i
      exact h j
    intro t j
    exact congrFun (congrFun t 0) j
  | succ n ih =>
    simp only [checkTrace,eval_yes,Bool.and_eq_true,each_eval,eval_equal,eval_atom,
      beq_iff_eq,next_eval,ih,counter]
    let large := observe e y
    let prev := counter m (fun i => e (restVec x i))
    change (∀ j, large 0 j=advance (e (x 0)) (restVec large 0) j) ∧
      restVec large=prev ↔ large=pushVec (advance (e (x 0)) (prev 0)) prev
    constructor
    · rintro ⟨p,t⟩
      have eq : large 0=advance (e (x 0)) (restVec large 0) := funext p
      rw [←t,←eq,join_rest]
    intro h
    rw [h,rest_push,head_push]
    exact ⟨fun _ => rfl,rfl⟩

abbrev CounterSize (n m : Nat) := (n+1)*((m+1)*8+2)

theorem checkTrace_size (x : Fin n → I) (y : TraceLabels I n m) :
    (checkTrace m x y).size ≤ CounterSize n m := by
  induction n with
  | zero =>
    rw [checkTrace]
    have h := each_size (k:=7) (fun j => equal (atom (y 0 j)) (lit false))
      (by intro _; simp [equal,size])
    unfold CounterSize
    rw [Nat.one_mul]
    omega
  | succ n ih =>
    let f := fun j => equal (atom (y 0 j)) (nextTerm (x 0) (restVec y 0) j)
    have h := each_size (k:=7) f (by intro i; simp [f,equal,size,next_size,prior_size])
    have t := ih (restVec x) (restVec y)
    change (each f).size+(checkTrace m (restVec x) (restVec y)).size+1≤_
    unfold CounterSize at *
    rw [Nat.succ_mul]
    omega

#print axioms counter_majority
#print axioms checkTrace_iff
#print axioms checkTrace_size
end PuzzleLogic
