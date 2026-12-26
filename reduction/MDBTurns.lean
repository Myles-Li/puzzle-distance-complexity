-- SPDX-License-Identifier: MIT
import MDBSwitches
/-! 额外模式位查表有明确的逐步费用，覆盖实际键值表而不假设隐含的函数调用。 -/
namespace MDBudget.Switches
open MDGrid (split crossings)
open MDGrid.Tables MDFlow MDCalls MDBudget.Output
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 3000
variable {T C : Type} [DecidableEq T] [DecidableEq C]
    (N : MDFlow.Net T C) (a : Bits T) {ρ : T → Bool} {xs : List (Port T C)}

def items (b : Data N) (xs : List (Port T C)) :=
  (rows N a b none xs).bind (visits N a b none)

def turns (b : Data N) (xs : List (Port T C)) :=
  let z := Bill.seek N.guard false a
  let u := (items N a b xs).bind (paint N b z.val)
  Bill.mk u.val (u.time+z.time+1)

theorem items_ok (b : Data N) (xs : List (Port T C)) :
    (items N a b xs).val=(series N b (lookup a) xs).val ∧
    (items N a b xs).time≤(series N b (lookup a) xs).time+
      (a.length+2)*xs.length+(a.length+2)*(expand N b (lookup a) none xs).val.length := by
  have h := rows_ok N a b none xs
  have w := visits_ok N a b none (expand N b (lookup a) none xs).val
  simp only [items,series,Bill.bind,h.1,w.1,true_and]
  omega

theorem indexed (k : a=N.taps.seq.map (fun i => (i,ρ i))) :
    lookup a=ρ ∧ a.length=N.taps.seq.length := by
  subst a
  exact ⟨funext (fun i => Bill.seek_spec i false N.taps.seq ρ (N.taps.every i)),
    List.length_map _ _⟩

theorem turns_ok (k : a=N.taps.seq.map (fun i => (i,ρ i))) (v : MDFlow.Valid N ρ xs) :
    (turns N a (spec N) xs).val=directions N ρ xs ∧
    (turns N a (spec N) xs).time≤(rescue N (spec N) ρ xs).time+
      5*((size N+1)*(size N+1)) := by
  have z := items_ok N a (spec N) xs
  obtain ⟨e,l⟩ := indexed N a (ρ:=ρ) k
  rw [e] at z
  have sp : (Bill.seek N.guard false a).val=ρ N.guard := congrFun e _
  have sp₁ := Bill.seek_time N.guard false a
  have w := requests N
  rw [Script.requests] at w
  have f := valid_length v
  let ys := widen (split N) ρ xs
  have t : ys.length=3*N.taps.seq.length+2*N.clocks.seq.length+
    2*(crossings N).seq.length := wide_length (N:=N) (v.widen (split N)) (crossings N)
  have len : (expand N (spec N) ρ none xs).val.length=ys.length :=
    congrArg List.length (expand_ok N ρ none xs).1
  rw [len] at z
  have g : a.length+2≤size N+1 := by omega
  have x := Nat.mul_le_mul g (show xs.length≤size N+1 by omega)
  have y := Nat.mul_le_mul g (show ys.length≤size N+1 by omega)
  have r := (rescue_ok N v).1
  refine ⟨?_,?_⟩
  · simp only [turns,Bill.bind,sp,z.1]
    exact r
  simp only [turns,Bill.bind,sp,z.1,rescue]
  have a₁ : size N+1≤(size N+1)*(size N+1) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  omega

#print axioms turns_ok
end MDBudget.Switches
