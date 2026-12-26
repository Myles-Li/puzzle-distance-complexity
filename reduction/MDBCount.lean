-- SPDX-License-Identifier: MIT
import MDBScan
import MDBVerify
/-!
长度恰为 k 的方向串与 k 对比特一一对应。两种不同的计费结论分别针对
多项式时间验证一个见证，以及确定性列出全部候选并计算精确答案。
-/
namespace MDBudget.Test
open MDJoin.Arrow Belt.Reversed DirectedTRVB MDFlow.Bip
set_option maxHeartbeats 1000000

def bits : Dir → Bool × Bool
  | .up => (false,false)
  | .down => (false,true)
  | .left => (true,false)
  | .right => (true,true)

def symbol : Bool × Bool → Dir
  | (false,false) => .up
  | (false,true) => .down
  | (true,false) => .left
  | (true,true) => .right

theorem bits_ok (d : Dir) : symbol (bits d)=d := by cases d <;> rfl
theorem symbol_ok (x : Bool × Bool) : bits (symbol x)=x := by
  obtain ⟨a,b⟩ := x; cases a <;> cases b <;> rfl

variable {n : Nat} {X : Normal n}
def guess (n : Nat) (X : Normal n) (k : Nat) (v : List (Bool × Bool)) :=
  (Bill.each (fun t => Bill.one (symbol t)) v).bind (testAt n X k)

theorem guess_ok (h : Belt.Solid n X) (k : Nat) (v : List (Bool × Bool)) :
    ((guess n X k v).val=true ↔
      Moves n X (v.map symbol) (rowGoal n) ∧ v.length=k) ∧
    (guess n X k v).time=2*v.length+1+rate n v.length+1 := by
  have t := Bill.each_uniform (fun x => Bill.one (symbol x)) v 1 (fun _ _ => rfl)
  rw [guess,Bill.bind]
  dsimp only
  rw [t]
  simp only [Bill.each_val,Bill.one,(testAt_ok h _ _).1,
    (testAt_ok h _ _).2,List.length_map,and_self]

theorem branches (h : Belt.Solid n X) (k : Nat) :
    Card (fun v => (guess n X k v).val=true) (census n X k) := by
  apply transfer (census_card h k) (List.map bits) (List.map symbol)
  · intro ds ok
    rw [(guess_ok h _ _).1,List.map_map]
    simpa [Function.comp_def,bits_ok] using ok
  intro v ok
  rw [(guess_ok h _ _).1] at ok
  rw [List.map_map,List.length_map]
  simpa [Function.comp_def,symbol_ok] using ok

def extensions (ss : List (List Dir)) (d : Dir) :=
  Bill.each (fun s => Bill.one (d::s)) ss

theorem extend_ok (ss : List (List Dir)) (a : List Dir) :
    (Bill.gather (extensions ss) a).val =
      DirectedTRVB.gather (fun d => ss.map (List.cons d)) a := by
  induction a with
  | nil => rfl
  | cons d a ih =>
    simp only [Bill.gather,ih,DirectedTRVB.gather]
    simp only [extensions,Bill.each_val,Bill.one]

def supply : Nat → Bill (List (List Dir))
  | 0 => ⟨[[]],1⟩
  | k+1 =>
    (supply k).bind (fun ss => Bill.gather (extensions ss) alphabet)

theorem supply_ok (k : Nat) :
    (supply k).val=strings k ∧ (supply k).time≤10*4^k := by
  induction k with
  | zero => exact ⟨rfl,by decide⟩
  | succ k ih =>
    rw [supply,Bill.bind]
    dsimp only
    rw [ih.1,extend_ok,strings]
    refine ⟨rfl,?_⟩
    have cap (d : Dir) (_ : d∈alphabet) : (extensions (strings k) d).time ≤ 2*4^k+1 := by
      rw [extensions,Bill.each_uniform (fun s => Bill.one (d::s)) (strings k) 1 (fun _ _ => rfl),strings_length]
      exact Nat.le_refl _
    have sz (d : Dir) (_ : d∈alphabet) : (extensions (strings k) d).val.length ≤ 4^k := by
      rw [extensions,Bill.each_val,List.length_map,strings_length]
      exact Nat.le_refl _
    have g := Bill.gather_time (extensions (strings k)) alphabet _ _ cap sz
    rw [show alphabet.length=4 from rfl] at g
    rw [Nat.pow_succ]
    have pos := Nat.pow_pos (a:=4) (n:=k) (by decide)
    omega


def tally (n : Nat) (X : Normal n) (k : Nat) :
    List (List Dir) → Bill Nat
  | [] => ⟨0,1⟩
  | d::ds =>
    let x := testAt n X k d
    let y := tally n X k ds
    ⟨if x.val then y.val+1 else y.val,x.time+y.time+1⟩

theorem tally_ok (h : Belt.Solid n X) (k : Nat) (ss : List (List Dir))
    (len : ∀ s,s∈ss → s.length=k) :
    (tally n X k ss).val=(ss.filter (verify n X)).length ∧
    (tally n X k ss).time=(rate n k+1)*ss.length+1 := by
  induction ss with
  | nil => simp [tally]
  | cons d ds ih =>
    have hd := len d (List.mem_cons_self _ _)
    have td := ih (fun s q => len s (List.mem_cons_of_mem _ q))
    have eq : (testAt n X k d).val=true ↔ verify n X d=true := by
      simp only [(testAt_ok h _ _).1,verify_iff h,hd,and_true]
    rw [tally,List.length_cons,Nat.mul_succ]
    dsimp only
    rw [td.1,td.2,(testAt_ok h _ _).2,hd]
    constructor
    · simp only [List.filter_cons,eq]
      split <;> rfl
    omega

def countAt (n : Nat) (X : Normal n) (k : Nat) :=
  (supply k).bind (tally n X k)

theorem countAt_ok (h : Belt.Solid n X) (k : Nat) :
    (countAt n X k).val=census n X k ∧
    (countAt n X k).time≤(rate n k+11)*4^k+2 := by
  have t := tally_ok h k (strings k) (fun s q => (strings_iff k s).mp q)
  rw [countAt,Bill.bind]
  dsimp only
  rw [(supply_ok k).1,t.1,t.2,strings_length,Nat.add_mul,Nat.add_mul]
  have := (supply_ok k).2
  exact ⟨rfl,by omega⟩

def countM (n : Nat) (X : Normal n) :=
  (priced n X).bind (countAt n X)

theorem countM_ok (h : Belt.Solid n X) :
    let M := Geo.score n X
    (countM n X).val=Manhattan n X ∧
    (countM n X).time≤3*(n*n-1)+3+(rate n M+11)*4^M+3 := by
  rw [countM,Bill.bind]
  dsimp only
  rw [(priced_ok _ _).1,(priced_ok _ _).2,(countAt_ok h _).1]
  have := (countAt_ok h (Geo.score n X)).2
  exact ⟨rfl,by omega⟩

#print axioms branches
#print axioms countAt_ok
#print axioms countM_ok


end MDBudget.Test
