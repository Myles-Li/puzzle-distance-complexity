-- SPDX-License-Identifier: MIT
-- 对每个变量只建立一次关联子句表。索引超出缓存时保留原定义，从而函数在整个类型上相等。
import LoopQFast
namespace LoopLock.Quant.Program
open Network Sparse
open SAT (Raw Formula Node Three)
open SAT.Node
set_option maxHeartbeats 900000
variable {α : Type} {q : Nat}

def table (f : Nat → α) : Nat → Nat → List α
  | _,0 => []
  | j,k+1 => f j :: table f (j+1) k

theorem table_correct (f : Nat → α) (j k i : Nat) (lt : i<k) :
    (table f j k).get? i=some (f (j+i)) := by
  induction k generalizing i j with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [show j+i.succ=j+1+i by omega]
      exact ih _ _ (by omega)

@[noinline] def cached (f : Nat → α) (l : List α) (j : Nat) : α :=
  match l.get? j with
  | some v => v
  | none => f j

def memo (k : Nat) (f : Nat → α) : Nat → α := cached f (table f 0 k)

theorem table_length (f : Nat → α) (j k : Nat) : (table f j k).length=k := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => rw [table,List.length_cons,ih]

theorem memo_eq (k : Nat) (f : Nat → α) : memo k f=f := by
  funext j
  rw [memo,cached]
  by_cases t : j<k
  · rw [table_correct f 0 k j t,Nat.zero_add]
  have n : (table f 0 k).get? j=none := List.get?_eq_none.mpr (by rw [table_length]; omega)
  rw [n]

def arcUsing (f : Formula) (cache : Nat → List Nat) : Node → Node → Bool
  | K i, L k | K i, U k => decide (i=k)
  | L i, K k | U i, K k => decide (k=i+1)
  | L i, G k j | G k j, L i => decide (i=k ∧ j=0)
  | U i, G k j | G k j, U i => decide (i=k ∧ j=(cache i).length)
  | G i j, A k l | A k l, G i j => decide (i=k ∧ j=l)
  | G i j, B k l | B k l, G i j => decide (i=k ∧ j=l+1)
  | A i j, B k l | B k l, A i j => decide (i=k ∧ j=l)
  | A i j, C k | C k, B i j => decide (((cache i).get? j).getD 0=k) && f.has i (((cache i).get? j).getD 0) true
  | B i j, C k | C k, A i j => decide (((cache i).get? j).getD 0=k) && f.has i (((cache i).get? j).getD 0) false
  | _, _ => false


theorem arcUsing_eq (f : Formula) : arcUsing f (sites f)=arc f := by
  funext a b
  cases a <;> cases b <;> rfl

def clear (covers : Nat → Option (Fin q)) : Node → Bool
  | K j => (covers j).isNone
  | _ => true

theorem clear_eq (cs : Raw) (q : Nat) (u v : Node) :
    clear (ownerAt cs q) u=permit cs false (fun _ : Fin q => false) u v := by
  cases u with
  | K j => cases e : ownerAt cs q j <;> simp [clear,permit,e]
  | _ => rfl

-- 用记录强制在调用邻接函数以前建立两张表。若只返回偏应用函数，
-- 编译器可将初始化计算推迟到每次调用，再次扫描整个变量表。
structure Index (q : Nat) where
  f : Formula
  a : Nat → List Nat
  b : Nat → Option (Fin q)

@[noinline] def prepared (cs : Raw) (q : Nat) : Index q :=
  let f := form cs q
  { f:=f
    a:=cached (sites f) (table (sites f) 0 f.vars)
    b:=cached (ownerAt cs q) (table (ownerAt cs q) 0 (f.vars+1)) }

def Index.test (r : Index q) (u v : Node) : Bool :=
  arcUsing r.f r.a u v && clear r.b u

theorem prepared_eq (cs : Raw) (q : Nat) : (prepared cs q).test=off cs q := by
  funext u v
  change (arcUsing (form cs q) (memo (form cs q).vars (sites (form cs q))) u v &&
      clear (memo ((form cs q).vars+1) (ownerAt cs q)) u) = _
  simp only [memo_eq,arcUsing_eq,off,cut,clear_eq _ _ _ v]

@[noinline] def withoutPins (pins xs : List Int) := xs.filter (fun x => decide (x∉pins))

def precomputed (cs : Raw) (q : Nat) : Family.Net (Fin q) :=
  { base:=withoutPins (marked cs q) (pool cs q)
    ids:=ids q
    pin:=pin cs
    dest:=dest cs
    core:=compiled (whole cs q) (prepared cs q).test }

theorem precomputed_eq (cs : Raw) (q : Nat) : precomputed cs q=net cs q := by
  rw [precomputed,prepared_eq]
  rfl

def from_order (cs : Raw) (x : Fin q → Bool) (pi : List Int) :=
  quick (precomputed cs q) x pi

theorem from_order_eq {cs : Raw} (h : Three cs) (x : Fin q → Bool) (pi : List Int) :
    from_order cs x pi=emit cs x pi := by
  rw [from_order,precomputed_eq]
  exact output_eq h x pi

def issue (cs : Raw) {d : Nat} (y : Guard.Word (Middle.dim q d)) :=
  from_order (Middle.wrap cs q d) y (Middle.plainOrder cs y)

theorem issue_ok {cs : Raw} {d : Nat} (h : Three cs) (hd : 1≤d)
    {y : Guard.Word (Middle.dim q d)} (a : ¬Middle.Matches y) :
    LegalLength (Middle.wrap cs q d) y (issue cs y) 0 := by
  rw [issue,from_order_eq (Middle.three h q d)]
  exact automatic_ok h hd a

end LoopLock.Quant.Program
#print axioms LoopLock.Quant.Program.precomputed
#print axioms LoopLock.Quant.Program.precomputed_eq
#print axioms LoopLock.Quant.Program.issue
#print axioms LoopLock.Quant.Program.issue_ok

