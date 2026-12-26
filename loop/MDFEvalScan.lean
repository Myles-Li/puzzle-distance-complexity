-- SPDX-License-Identifier: MIT
-- 真值实表按输入和门编号顺次增长。每个 NAND 只扫描两次当前真值表。
import MDFBooleanTable
import MDBScan
namespace MDBudget.FromCircuit
open DirectedTRVB MDFlow MDFlow.Boolean MDBudget.Input
variable {I : Type} {q : Nat}
set_option maxHeartbeats 500000

def consecutive {q : Nat} : Nat → List (Fin q) → Prop
  | _,[] => True
  | d,j::js => j.val=d ∧ consecutive (d+1) js

theorem shifted (d : Nat) (xs : List (Fin q)) (h : consecutive d xs) :
    consecutive (d+1) (xs.map Fin.succ) := by
  induction xs generalizing d with
  | nil => trivial
  | cons j js ih =>
    exact ⟨congrArg Nat.succ h.1,ih _ h.2⟩

theorem inOrder (q : Nat) : consecutive 0 (finite q).seq := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨rfl,shifted _ _ ih⟩

abbrev Data (I : Type) (q : Nat) := List (Signal I q × Bool)
def bindings (w : Signal I q → Bool) (xs : List (Signal I q)) := xs.map (fun i => (i,w i))

variable [DecidableEq I]

def fire (a : Data I q) : Rule I q → Bill Bool
  | .fixed b => .one b
  | .nand x y =>
    let c := Bill.seek x false a
    let d := Bill.seek y false a
    ⟨!(c.val && d.val),c.time+d.time+1⟩

theorem fire_ok (w : Signal I q → Bool) (xs : List (Signal I q))
    {d : Nat} (p : ∀ s,visible d s → s∈xs) (r : Rule I q) (a : r.allowed d) :
    (fire (bindings w xs) r).val=r.run w ∧
    (fire (bindings w xs) r).time≤2*xs.length+3 := by
  cases r with
  | fixed _ => exact ⟨rfl,by simp [fire,Bill.one]⟩
  | nand x y =>
    have t := Bill.seek_time x false (bindings w xs)
    have u := Bill.seek_time y false (bindings w xs)
    simp only [bindings,List.length_map] at t u
    simp only [fire,bindings,Rule.run,Bill.seek_spec x false xs w (p x a.1),
      Bill.seek_spec y false xs w (p y a.2)]
    exact ⟨trivial,by omega⟩

def step (a : Data I q) (g : Entry I q) : Bill (Data I q) :=
  let b := fire a g.2
  let u := Input.append a [(Sum.inr g.1,b.val)]
  ⟨u.val,u.time+b.time+1⟩

variable (D : Circuit I q) (x : I → Bool)

theorem step_ok (h : D.Ordered) (xs : List (Signal I q)) (j : Fin q)
    (p : ∀ s,visible j.val s → s∈xs) :
    let b := step (bindings (D.eval x) xs) (item D j)
    b.val=bindings (D.eval x) (xs++[Sum.inr j]) ∧ b.time≤3*xs.length+5 := by
  have a := fire_ok (D.eval x) xs p _ (h j)
  dsimp only [step,item]
  rw [(append_ok _ _).1,(append_ok _ _).2,a.1,←D.sound h x j]
  simp only [bindings,List.length_map,List.map_append,List.map_cons,List.map_nil]
  simp only [bindings] at a
  exact ⟨trivial,by omega⟩

def scanGates (a : Data I q) : List (Entry I q) → Bill (Data I q)
  | [] => .one a
  | g::gs =>
    let b := step a g
    let c := scanGates b.val gs
    ⟨c.val,b.time+c.time+1⟩

theorem advance (xs : List (Signal I q)) (j : Fin q)
    (p : ∀ s,visible j.val s → s∈xs) :
    ∀ s,visible (j.val+1) s → s∈xs++[Sum.inr j] := by
  rintro (i|k) h
  · exact mem_plus.mpr (.inl (p _ trivial))
  change k.val<j.val+1 at h
  by_cases e : k.val=j.val
  · rw [Fin.ext e]
    exact mem_plus.mpr (.inr (List.mem_cons_self _ _))
  exact mem_plus.mpr (.inl (p _ (show k.val<j.val by omega)))

theorem scan_ok (h : D.Ordered) (b : Nat) (xs : List (Signal I q)) (ys : List (Fin q))
    (d : Nat) (p : ∀ s,visible d s → s∈xs) (c : consecutive d ys)
    (limit : xs.length+ys.length≤b) :
    let a := scanGates (bindings (D.eval x) xs) (ys.map (item D))
    a.val=bindings (D.eval x) (xs++ys.map Sum.inr) ∧
    a.time≤(3*b+6)*ys.length+1 := by
  induction ys generalizing xs d with
  | nil => simp [scanGates,Bill.one]
  | cons j js ih =>
    obtain ⟨e,f⟩ := c
    subst d
    have u := step_ok D x h xs j p
    have m := ih (xs++[Sum.inr j]) (j.val+1) (advance xs j p) f (by
      simp only [List.length_append,List.length_cons,List.length_nil] at *
      omega)
    dsimp only at u m
    simp only [List.map_cons,scanGates,List.length_cons,Nat.mul_succ]
    rw [u.1,m.1,List.append_assoc,List.singleton_append]
    simp only [List.length_cons] at limit
    exact ⟨rfl,by omega⟩

#print axioms scan_ok
end MDBudget.FromCircuit
