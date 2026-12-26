-- SPDX-License-Identifier: MIT
-- 出端所在列号决定横线高度，求出所有高度的和。
import MDTrackTotal
namespace MDGrid
open MDScene DirectedTRVB
variable {A T C : Type}

theorem mass.sameOn {f g : A → Nat} (l : List A) (eq : ∀ a ∈ l, f a=g a) :
    mass f l=mass g l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [mass.cons,mass.cons,eq x (List.mem_cons_self _ _),ih]
    exact fun _ m => eq _ (List.mem_cons_of_mem _ m)

theorem mass.mono {f g : A → Nat} (l : List A) (le : ∀ a, f a ≤ g a) :
    mass f l ≤ mass g l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih => exact Nat.add_le_add (le x) ih

theorem mass.positions [DecidableEq A] (l : List A) (a : Apart l) :
    2*mass (fun x => pos x l) l + l.length = l.length*l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have e (y) (m : y∈l) : pos y (x::l) = pos y l + 1 := by
      rw [pos,if_neg (fun eq : y=x => a.1 (eq ▸ m))]
    have t := ih a.2
    rw [mass.cons,mass.sameOn _ e,mass.add,mass.const]
    simp only [pos,if_pos,List.length_cons,Nat.mul_succ,Nat.succ_mul]
    omega

variable [DecidableEq T] [DecidableEq C] (N : MDFlow.Net T C)

theorem tap_level (t : T) :
    mass (row N) (tapList t) = 23 + 24*tapIndex N t := by
  simp [tapList,mass.cons,mass.nil,row,col,column,head,owner,slot]; omega

theorem clock_level (c : C) :
    mass (row N) (clkList c) = 17 + 16*(N.taps.seq.length + pos c N.clocks.seq) := by
  simp [clkList,mass.cons,mass.nil,row,col,column,head,owner,slot,clockIndex]; omega

theorem row_sum :
    let a := N.taps.seq.length
    let b := N.clocks.seq.length
    mass (row N) (pins N).seq =
      12*(a*a)+16*(a*b)+8*(b*b)+11*a+9*b+1 := by
  have u : 2*mass (tapIndex N) N.taps.seq+N.taps.seq.length =
      N.taps.seq.length*N.taps.seq.length := mass.positions _ N.taps.clean
  have v := mass.positions _ N.clocks.clean
  have r : row N none=1 := rfl
  change mass _ (none::(gather tapList N.taps.seq ++ gather clkList N.clocks.seq))=_
  rw [mass.cons,r,mass.join,mass.collect,mass.collect,
    mass.same (tap_level N),mass.same (clock_level N),
    mass.add,mass.add,mass.muli,mass.muli,mass.add,mass.const,mass.const,mass.const]
  unfold tapIndex at *
  omega

end MDGrid
#print axioms MDGrid.row_sum
