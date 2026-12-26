-- SPDX-License-Identifier: MIT
import HammingD2

/-! 以有限公式表示自适应询问的核验谓词。深度 n 的全树允许按此前全部回答分支。
    生成目标式时不读取真实回答，只逐个枚举假想的 n 位串和给定的询问节点。 -/
namespace PuzzleLogic
open SwitchCost Form
variable {I J V L : Type} {n k : Nat}

inductive Questions (I J : Type) : Nat → Type where
  | stop : Questions I J 0
  | ask {n : Nat} (test : Form (Sum I J)) (next : Bool → Questions I J n) : Questions I J (n+1)

def asPlan (sample : V → J → Bool) : {n : Nat} → Questions I J n → Plan (I → Bool) V n
  | 0,.stop => .done
  | _+1,.ask test next =>
    .node (fun u v => eval (labels u (sample v)) test) (fun b => asPlan sample (next b))

def TreeBound (k : Nat) : {n : Nat} → Questions I J n → Prop
  | 0,.stop => True
  | _+1,.ask test next => test.size≤k ∧ ∀ b, TreeBound k (next b)

def pathTest : {n : Nat} → Questions I J n →
    (Fin n → L) → (Fin n → I → L) → (Fin n → J → L) → Form L
  | 0,.stop,_,_,_ => lit true
  | _+1,.ask test next,z,u,v =>
    let branch := fun b => pathTest (next b) (restVec z) (restVec u) (restVec v)
    let localTest := test.rename (stitch (u 0) (v 0))
    either (yes (neg (atom (z 0))) (branch false))
           (yes (atom (z 0)) (yes localTest (branch true)))

theorem pathTest_eval (sample : V → J → Bool) (p : Questions I J n)
    (z : Fin n → L) (u : Fin n → I → L) (v : Fin n → J → L) (e : L → Bool)
    (vals : Fin n → V) (tags : ∀ i j, e (v i j)=sample (vals i) j) :
    eval e (pathTest p z u v)=
      verifyPlan (asPlan sample p) (fun i => e (z i)) (fun i j => e (u i j)) vals := by
  induction p with
  | stop => rfl
  | @ask n test next ih =>
    have branch (b : Bool) :=
      ih b (restVec z) (restVec u) (restVec v) (restVec vals) (fun i j => tags i.succ j)
    have head : (fun i => e (stitch (u 0) (v 0) i)) =
        labels (fun i => e (u 0 i)) (sample (vals 0)) := by
      funext i
      cases i with
      | inl i => rfl
      | inr j => exact tags 0 j
    simp only [pathTest,eval_either,eval_yes,eval_neg,eval_atom,branch,rename_eval,
      head,asPlan,verifyPlan]
    cases e (z 0) <;> simp [restVec] <;> rfl

abbrev TreeSize (n k : Nat) := 2^n*(k+9)

theorem pathTest_size (p : Questions I J n) (z : Fin n → L)
    (u : Fin n → I → L) (v : Fin n → J → L) (t : TreeBound k p) :
    (pathTest p z u v).size+k+8 ≤ TreeSize n k := by
  induction p with
  | stop => simp [pathTest,size,TreeSize]; omega
  | @ask n test next ih =>
    rw [TreeBound] at t
    have l := ih false (restVec z) (restVec u) (restVec v) (t.2 false)
    have r := ih true (restVec z) (restVec u) (restVec v) (t.2 true)
    simp only [pathTest,either,yes,neg,size,rename_size]
    unfold TreeSize at *
    rw [Nat.pow_succ,Nat.mul_comm (2^n) 2,Nat.mul_assoc]
    omega

def equalBits (z : Fin n → L) (b : Bits n) : Form L :=
  each (fun i => equal (atom (z i)) (lit (b i)))

theorem equalBits_iff (z : Fin n → L) (b : Bits n) (e : L → Bool) :
    eval e (equalBits z b)=true ↔ (fun i => e (z i))=b := by
  simp only [equalBits,each_eval,eval_equal,eval_atom,eval_lit,beq_iff_eq]
  exact ⟨fun h => funext h,fun h => congrFun h⟩

theorem equalBits_size (z : Fin n → L) (b : Bits n) : (equalBits z b).size≤n*4+1 :=
  each_size (k:=3) _ (by intro _; simp [equal,size])

def impliesBit (p : Form L) (v : Bool) := op (fun x y => !x || y) p (lit v)

theorem impliesBit_iff (e : L → Bool) (p : Form L) (v : Bool) :
    eval e (impliesBit p v)=true ↔ (eval e p=true → v=true) := by
  change (!eval e p || v)=true ↔ _
  cases eval e p <;> simp

/-- 仅在 2^n 受多项式界控制时使用。后续代入 rank 和反码的单一位测试。 -/
def answerTable (z : Fin n → L) (h : Bits n → Bool) : Form L :=
  every (fun b => impliesBit (equalBits z b) (h b)) (words n)

theorem table_eval (z : Fin n → L) (h : Bits n → Bool) (e : L → Bool) :
    eval e (answerTable z h)=h (fun i => e (z i)) := by
  have same : eval e (answerTable z h)=true ↔ h (fun i => e (z i))=true := by
    simp only [answerTable,every_eval,impliesBit_iff,equalBits_iff,(words_list n).2,
      true_implies]
    exact ⟨fun f => f _ rfl,fun p b t => t ▸ p⟩
  cases a : eval e (answerTable z h) <;> cases t : h (fun i => e (z i)) <;>
    simp [a,t] at same ⊢

abbrev TableSize (n : Nat) := 2^n*(n*4+4)+1

theorem table_size (z : Fin n → L) (h : Bits n → Bool) :
    (answerTable z h).size ≤ TableSize n := by
  unfold TableSize answerTable
  rw [←words_size]
  apply every_size (k:=n*4+3)
  intro i
  change (equalBits z i).size+1+1≤_
  have := equalBits_size z i
  omega

#print axioms pathTest_eval
#print axioms pathTest_size
#print axioms table_eval
#print axioms table_size
end PuzzleLogic
