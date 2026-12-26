-- SPDX-License-Identifier: MIT
import MDBGraph
/-!
直接检查输出实表，逐项读入编号及坐标，不调用隐藏的位置函数。
将每个两位组解释为一个方向。非指定长度见证明确拒绝。
-/
namespace MDBudget.Rows
open MDVisit MDJoin MDJoin.Arrow Belt.Reversed Output
set_option maxHeartbeats 1700000
set_option maxRecDepth 4000

abbrev Rows (n : Nat) := List (Number n × Cell)
def rows (n : Nat) (X : Normal n) (is : List (Number n)) : Rows n :=
  is.map (fun i => (i,X.1 i))

def distance (n : Nat) : Rows n → Bill Nat
  | [] => ⟨0,1⟩
  | (i,x)::is =>
    let t := distance n is
    ⟨Geo.md (cell n i) x+t.val,t.time+2⟩

def check (n : Nat) (p : Cell) (ds : List Dir) : Rows n → Bill Bool
  | [] =>
    let t := blank n p ds
    ⟨t.out,t.time⟩
  | (i,x)::is =>
    let r := check n p ds is
    let t := scan p x ds
    ⟨decide (t.out=cell n i) && r.val,r.time+t.time+1⟩

theorem distance_ok (n : Nat) (X : Normal n) (is : List (Number n)) :
    distance n (rows n X is)=Test.mass n X is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change distance n ((i,X.1 i)::rows n X is)=_
    rw [distance,ih]; rfl

theorem check_ok (n : Nat) (X : Normal n) (ds : List Dir) (is : List (Number n)) :
    check n X.2 ds (rows n X is)=
      ⟨(table n X ds is).out,(table n X ds is).time⟩ := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change check n X.2 ds ((i,X.1 i)::rows n X is)=_
    rw [check,ih]; rfl

def verifyAt (n : Nat) (a : Sheet n) (k : Nat) (ds : List Dir) : Bill Bool :=
  let r := check n a.2 ds a.1
  ⟨decide (ds.length=k) && r.val,r.time+ds.length+2⟩

def verifyM (n : Nat) (a : Sheet n) (ds : List Dir) :=
  (distance n a.1).bind (fun m => verifyAt n a m ds)

def price (n k : Nat) := k+1+(n*n-1)*(k+2)+k+2
variable {n : Nat} {X : Normal n}

theorem mass (n : Nat) (X : Normal n) :
    (distance n (entries n X).1).val=Geo.score n X ∧
    (distance n (entries n X).1).time=2*(n*n-1)+1 := by
  change (distance n (rows n X (Geo.labels n))).val=_ ∧
    (distance n (rows n X (Geo.labels n))).time=_
  rw [distance_ok,(Test.mass_ok _ _ _).1,(Test.mass_ok _ _ _).2,Geo.labels,Belt.index_size]
  exact ⟨rfl,rfl⟩

theorem verifyAt_ok (h : Belt.Solid n X) (k : Nat) (ds : List Dir) :
    ((verifyAt n (entries n X) k ds).val=true ↔ Moves n X ds (rowGoal n) ∧ ds.length=k) ∧
    (verifyAt n (entries n X) k ds).time=price n ds.length := by
  have e := timed h ds
  have r : check n (entries n X).2 ds (entries n X).1=
      ⟨(table n X ds (Geo.labels n)).out,(table n X ds (Geo.labels n)).time⟩ := check_ok _ _ _ _
  simp only [verifyAt,r,Bool.and_eq_true,decide_eq_true_eq,e.1,e.2,price,and_comm,and_self]

theorem verifyM_ok (h : Belt.Solid n X) (ds : List Dir) :
    ((verifyM n (entries n X) ds).val=true ↔
      Moves n X ds (rowGoal n) ∧ ds.length=Geo.score n X) ∧
    (verifyM n (entries n X) ds).time=2*(n*n-1)+1+price n ds.length+1 := by
  simp only [verifyM,Bill.bind,(mass _ _).1,(mass _ _).2,
    (verifyAt_ok h _ _).1,(verifyAt_ok h _ _).2,and_self]

def guess (n : Nat) (a : Sheet n) (v : List (Bool × Bool)) :=
  (Bill.each (fun t => Bill.one (Test.symbol t)) v).bind (verifyM n a)

theorem guess_ok (h : Belt.Solid n X) (v : List (Bool × Bool)) :
    ((guess n (entries n X) v).val=true ↔
      (Test.guess n X (Geo.score n X) v).val=true) ∧
    (guess n (entries n X) v).time=
      2*v.length+1+(2*(n*n-1)+1+price n v.length+1)+1 := by
  rw [guess,Bill.bind]
  dsimp only
  rw [Bill.each_uniform (fun x => Bill.one (Test.symbol x)) v 1 (fun _ _ => rfl)]
  simp only [Bill.each_val,Bill.one,(verifyM_ok h _).1,(verifyM_ok h _).2,
    (Test.guess_ok h _ _).1,List.length_map,and_self]

theorem counted (h : Belt.Solid n X) :
    MDFlow.Bip.Card (fun v => (guess n (entries n X) v).val=true) (Manhattan n X) := by
  have e : (fun v => (guess n (entries n X) v).val=true)=
      (fun v => (Test.guess n X (Geo.score n X) v).val=true) :=
    funext (fun v => propext (guess_ok h v).1)
  rw [e]
  exact Test.branches h _

#print axioms verifyM_ok
#print axioms counted
end MDBudget.Rows
