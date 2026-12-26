-- SPDX-License-Identifier: MIT
import MDBParse
/-!
一个验证器同时覆盖给定步长和曼哈顿步长。数组无需任何合法性承诺。
每步正好两位，统计全部接受的位对表，非法输入没有接受分支。
-/
namespace MDBudget.Raster
open MDVisit MDJoin MDJoin.Arrow ClearRows Belt.Reversed
open MDFlow.Bip (Card)
set_option maxHeartbeats 2000000
set_option maxRecDepth 5400
variable {n : Nat} {a : Array Nat} {X : Normal n}

def price (n : Nat) (X : Normal n) : Option Nat → Bill Nat
  | some k => .one k
  | none => Test.priced n X

def wanted (n : Nat) (X : Normal n) (k : Option Nat) := k.getD (Geo.score n X)

theorem price_ok (n : Nat) (X : Normal n) (k : Option Nat) :
    (price n X k).val=wanted n X k ∧ (price n X k).time≤3*(n*n-1)+3 := by
  cases k with
  | none => exact ⟨(Test.priced_ok _ _).1,Nat.le_of_eq (Test.priced_ok _ _).2⟩
  | some k => exact ⟨rfl,by change 1≤3*(n*n-1)+3;omega⟩

def compare (n : Nat) (a : Array Nat) (k : Option Nat) (ds : List Dir) :
    Option (Normal n) → Bill Bool
  | none => .one false
  | some x =>
    let q := price n x k
    let p := play n x.2 a ds
    ⟨decide (ds.length=q.val) && p.val,q.time+p.time+ds.length+2⟩

def check (n : Nat) (a : Array Nat) (k : Option Nat) (ds : List Dir) :=
  (parse n a).bind (compare n a k ds)

theorem check_valid (h : Belt.Solid n X) (p : Packed n X a) (k : Option Nat) (ds : List Dir) :
    ((check n a k ds).val=true ↔ Moves n X ds (rowGoal n) ∧ ds.length=wanted n X k) ∧
    (check n a k ds).time≤16*a.size+5*ds.length+16 := by
  have b := parse_ok.mpr ⟨h,p⟩
  have c := parse_time n a
  have t := price_ok n X k
  have s := play_ok h p ds
  unfold time at s
  have z := p.extent
  simp only [check,Bill.bind,b,compare,Bool.and_eq_true,decide_eq_true_eq,t.1,s.1,verify_iff h]
  exact ⟨and_comm,by omega⟩

theorem check_false (h : (parse n a).val=none) (k : Option Nat) (ds : List Dir) :
    (check n a k ds).val=false ∧ (check n a k ds).time≤16*a.size+5*ds.length+16 := by
  have z := parse_time n a
  simp only [check,Bill.bind,h,compare,Bill.one,true_and]
  omega

theorem check_time (n : Nat) (a : Array Nat) (k : Option Nat) (ds : List Dir) :
    (check n a k ds).time≤16*a.size+5*ds.length+16 := by
  cases eq : (parse n a).val with
  | none => exact (check_false eq k ds).2
  | some _ => exact (check_valid (parse_ok.mp eq).1 (parse_ok.mp eq).2 k ds).2

def accept (n : Nat) (a : Array Nat) (k : Option Nat) (v : List (Bool × Bool)) :=
  (Bill.each (fun t => Bill.one (Test.symbol t)) v).bind (check n a k)

theorem accept_time (n : Nat) (a : Array Nat) (k : Option Nat) (v : List (Bool × Bool)) :
    (accept n a k v).time≤16*a.size+7*v.length+18 := by
  have t := Bill.each_uniform (fun x => Bill.one (Test.symbol x)) v 1 (fun _ _ => rfl)
  have h := check_time n a k (v.map (fun s => Test.symbol s))
  rw [List.length_map] at h
  rw [accept,Bill.bind]
  dsimp only
  rw [t]
  simp only [Bill.each_val,Bill.one]
  omega

theorem accepted (h : Belt.Solid n X) (p : Packed n X a) (k : Option Nat)
    (v : List (Bool × Bool)) :
    (accept n a k v).val=true ↔
      Moves n X (v.map Test.symbol) (rowGoal n) ∧ v.length=wanted n X k := by
  simp only [accept,Bill.bind,Bill.each_val,Bill.one,(check_valid h p _ _).1,List.length_map]

theorem accept_count (h : Belt.Solid n X) (p : Packed n X a) (k : Option Nat) :
    Card (fun v => (accept n a k v).val=true) (census n X (wanted n X k)) := by
  have same : (fun v => (accept n a k v).val=true)=
      (fun v => (Test.guess n X (wanted n X k) v).val=true) :=
    funext (fun v => propext ((accepted h p k v).trans (Test.guess_ok h _ v).1.symm))
  rw [same]
  exact Test.branches h _

theorem malformed (h : ¬∃ X,Belt.Solid n (X : Normal n) ∧ Packed n X a) (k : Option Nat) :
    Card (fun v => (accept n a k v).val=true) 0 := by
  have no : (parse n a).val=none := by
    cases e : (parse n a).val with
    | none => rfl
    | some x => exact False.elim (h ⟨x,parse_ok.mp e⟩)
  exact ⟨[],trivial,by intro v;simp [accept,Bill.bind,(check_false no _ _).1],rfl⟩

theorem branch_cap (h : (accept n a none v).val=true) :
    v.length≤2*(n-1)*(n*n-1) := by
  cases e : (parse n a).val with
  | none => simp [accept,Bill.bind,(check_false e _ _).1] at h
  | some x =>
    obtain ⟨g,p⟩ := parse_ok.mp e
    have t := ((accepted g p none v).mp h).2
    rw [t]
    exact Test.reach g

#print axioms accept_time
#print axioms accept_count
#print axioms malformed
#print axioms branch_cap
end MDBudget.Raster
