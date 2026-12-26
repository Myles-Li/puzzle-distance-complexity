-- SPDX-License-Identifier: MIT
import MDBSystem
/-!
每个输入端口最多读取一个模式位。从普通键值表顺序查找该位并记入费用，
再把查表费用加到已有的物理展开和日志遍历上。
-/
namespace MDBudget.Switches
open MDGrid MDGrid.Tables MDFlow MDCalls MDBudget.Output
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 3000
variable {T C X : Type} [DecidableEq T] [DecidableEq C]

abbrev Bits (T : Type) := List (T × Bool)

def lookup (a : Bits T) (t : T) : Bool := (Bill.seek t false a).val
def row (a : Bits T) : Port T C → Bill (Port T C)
  | .tap t i =>
    let k := Bill.seek t false a
    ⟨if k.val=i then .back t else .tap t i,k.time⟩
  | .back t =>
    let k := Bill.seek t false a
    ⟨.tap t k.val,k.time⟩
  | .clock c b => .one (.clock c b)

def step (a : Bits T) : Mark T C X → Bill (Mark T C X)
  | .inl i =>
    let k := row a i
    ⟨.inl k.val,k.time⟩
  | .inr x => .one (.inr x)

theorem row_le (a : Bits T) (i : Port T C) :
    (row a i).val=out (lookup a) i ∧ (row a i).time≤a.length+1 := by
  cases i with
  | tap t _ | back t => exact ⟨rfl,Bill.seek_time t false a⟩
  | clock _ _ => exact ⟨rfl,Nat.succ_le_succ (Nat.zero_le _)⟩

theorem step_le (a : Bits T) (i : Mark T C X) :
    (step a i).val=wideOut (lookup a) i ∧ (step a i).time≤a.length+1 := by
  cases i with
  | inl i => exact ⟨congrArg Sum.inl (row_le a i).1,(row_le a i).2⟩
  | inr _ => exact ⟨rfl,Nat.succ_le_succ (Nat.zero_le _)⟩

variable (N : MDFlow.Net T C) (a : Bits T)


def rows (b : Data N) (p : Pin T C) : List (Port T C) → Bill (Marks N)
  | [] => tag (via N b p) Sum.inr
  | i::xs =>
    let z := row a i
    let q := rows b (some z.val) xs
    let k := cat (tag (via N b p) Sum.inr) (push (.inl i) q)
    ⟨k.val,k.time+z.time+1⟩

theorem rows_ok (b : Data N) (p : Pin T C) (xs : List (Port T C)) :
    (rows N a b p xs).val=(expand N b (lookup a) p xs).val ∧
    (rows N a b p xs).time≤(expand N b (lookup a) p xs).time+(a.length+2)*xs.length := by
  induction xs generalizing p with
  | nil => rw [rows,expand];simp
  | cons i xs ih =>
    have q := ih (some (out (lookup a) i))
    have l := row_le a i
    rw [rows,expand,List.length_cons,Nat.mul_succ]
    simp only [cat,push,l.1,q.1,true_and]
    omega

def visits (b : Data N) (p : WidePin N) : Marks N → Bill (Journal N)
  | [] => journal N b (lookup a) p []
  | x::xs =>
    let i := post N b p
    let j := post N b i.val.2.2.2
    let z := step a x
    let y := z.val
    let u := post N b (some x)
    let v := post N b (some y)
    let t := visits b (some y) xs
    ⟨(.inr p,i.val.2.1,j.val.1)::(.inl (node x),u.val.1,v.val.2.1)::t.val,
      i.time+j.time+u.time+v.time+t.time+4+z.time+1⟩

theorem visits_ok (b : Data N) (p : WidePin N) (xs : Marks N) :
    (visits N a b p xs).val=(journal N b (lookup a) p xs).val ∧
    (visits N a b p xs).time≤(journal N b (lookup a) p xs).time+(a.length+2)*xs.length := by
  induction xs generalizing p with
  | nil => rw [visits];simp
  | cons x xs ih =>
    have q := ih (some (wideOut (lookup a) x))
    have l := step_le a x
    rw [visits,journal,List.length_cons,Nat.mul_succ]
    simp only [l.1,q.1,true_and]
    omega

#print axioms visits_ok
#print axioms rows_ok
end MDBudget.Switches
