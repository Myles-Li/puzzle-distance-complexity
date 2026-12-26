-- SPDX-License-Identifier: MIT
import MDBArray
/-!
数组就地更新模型的线性方向串验证器。逐步检查是否越界，在终点逐张核对。
结果等价于逐牌独立跟踪。对越界方向立即拒绝。
-/
namespace MDBudget.Raster
open ClearRows MDVisit MDJoin MDJoin.Arrow Belt.Reversed
set_option maxHeartbeats 2000000
variable {n : Nat} {p : Cell} {X : Normal n} {a : Array Nat}

theorem locate_ok (full : Belt.Solid n X) (state : Packed n X a)
    (fit : InBoard n p) (i : Number n) :
    a.getD (offset n p) 0=i.val+1 ↔ X.1 i=p := by
  constructor
  · intro e
    by_cases same : p=X.2
    · rw [same,state.blank] at e; contradiction
    obtain ⟨j,hj⟩ := full.2 p fit same
    rw [←hj,state.tile] at e
    exact (Fin.ext (Nat.succ.inj e) : j=i) ▸ hj
  intro e
  rw [←e]
  exact state.tile i

def finish (n : Nat) (p : Cell) (a : Array Nat) :=
  let l := Test.labels n
  (⟨decide (p=((n:Int),(n:Int))) &&
    l.val.all (fun i => decide (a.getD i.val 0=i.val+1)),
    l.time+2*l.val.length+2⟩ : Bill Bool)

theorem finish_ok (full : Belt.Solid n X) (state : Packed n X a) :
    ((finish n X.2 a).val=true ↔ X=rowGoal n) ∧
    (finish n X.2 a).time=3*(n*n-1)+3 := by
  simp only [finish,(Test.labels_ok n).1,(Test.labels_ok n).2,
    Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · constructor
    · rintro ⟨e,b⟩
      refine Prod.ext ?_ e
      funext i
      apply (locate_ok full state (cell_inside n i).1 i).mp
      rw [target_slot]
      exact b i (Geo.complete_labels _ _)
    rintro rfl
    refine ⟨rfl,fun i _ => ?_⟩
    have k := state.tile i
    change a.getD (offset n (cell n i)) 0=_ at k
    rwa [target_slot] at k
  rw [Geo.labels,Belt.index_size]
  omega

def time (n k : Nat) := 3*(n*n-1)+3+4*k

def play (n : Nat) (p : Cell) (a : Array Nat) : List Dir → Bill Bool
  | [] => finish n p a
  | d::ds =>
    let q := Arrow.next p d
    if insideB n q then
      let t := play n q (slide n a p q) ds
      ⟨t.val,t.time+4⟩
    else ⟨false,1⟩

theorem play_ok (full : Belt.Solid n X) (state : Packed n X a) (ds : List Dir) :
    ((play n X.2 a ds).val=true ↔ Arrow.verify n X ds=true) ∧
    (play n X.2 a ds).time≤time n ds.length := by
  induction ds generalizing X a with
  | nil =>
    have f := finish_ok full state
    rw [play,verify_base,time,List.length_nil,Nat.mul_zero,Nat.add_zero]
    exact ⟨f.1,Nat.le_of_eq f.2⟩
  | cons d ds ih =>
    have near := adjacent X.2 d
    have ne : Arrow.next X.2 d≠X.2 := by intro e;rw [e] at near;unfold Adj at near;omega
    rw [play,verify_step,List.length_cons,time,Nat.mul_succ]
    dsimp only
    split
    · rename_i onBoard
      have fit : InBoard n (Arrow.next X.2 d) := of_decide_eq_true onBoard
      have nxt := ih (full.take fit near).2 (slide_ok full state fit ne)
      unfold time at nxt
      dsimp only [Belt.next] at nxt
      dsimp only
      simp only [fit,true_and]
      exact ⟨nxt.1,by omega⟩
    rename_i off
    have bad : ¬InBoard n (Arrow.next X.2 d) := fun h => off (decide_eq_true h)
    simp only [bad,false_and,Bool.false_eq_true,true_and]
    omega


def test (n : Nat) (b : Output.Sheet n) (k : Nat) (ds : List Dir) : Bill Bool :=
  let a := load n b
  let t := play n b.2 a.val ds
  ⟨decide (ds.length=k) && t.val, a.time+t.time+ds.length+2⟩

theorem test_ok (full : Belt.Solid n X) (k : Nat) (ds : List Dir) :
    ((test n (Output.entries n X) k ds).val=true ↔
      Moves n X ds (rowGoal n) ∧ ds.length=k) ∧
    (test n (Output.entries n X) k ds).time ≤ 5*(n*n)+5*ds.length+7 := by
  have a := load_ok full
  have p := play_ok full a.1 ds
  have t := p.2
  unfold time at t
  simp only [test,a.2,Bool.and_eq_true,decide_eq_true_eq]
  change (ds.length=k ∧ (play n X.2 _ ds).val=true ↔ _) ∧
    (_ + (play n X.2 _ ds).time + ds.length+2 ≤ _)
  rw [p.1,verify_iff full]
  have z := Nat.zero_le (n*n)
  exact ⟨and_comm,by omega⟩

def testM (n : Nat) (b : Output.Sheet n) (ds : List Dir) :=
  (Rows.distance n b.1).bind (fun k => test n b k ds)

theorem testM_ok (full : Belt.Solid n X) (ds : List Dir) :
    ((testM n (Output.entries n X) ds).val=true ↔
      Moves n X ds (rowGoal n) ∧ ds.length=Geo.score n X) ∧
    (testM n (Output.entries n X) ds).time≤7*(n*n)+5*ds.length+9 := by
  have p := test_ok full (Geo.score n X) ds
  have z := Nat.zero_le (n*n)
  simp only [testM,Bill.bind,(Rows.mass _ _).1,(Rows.mass _ _).2]
  exact ⟨p.1,by omega⟩

def guess (n : Nat) (b : Output.Sheet n) (v : List (Bool×Bool)) :=
  (Bill.each (fun t => Bill.one (Test.symbol t)) v).bind (testM n b)

theorem guess_ok (full : Belt.Solid n X) (v : List (Bool×Bool)) :
    ((guess n (Output.entries n X) v).val=true ↔
      (Rows.guess n (Output.entries n X) v).val=true) ∧
    (guess n (Output.entries n X) v).time ≤ 7*(n*n)+7*v.length+11 := by
  rw [guess,Bill.bind]
  dsimp only
  rw [Bill.each_uniform (fun x => Bill.one (Test.symbol x)) v 1 (fun _ _ => rfl)]
  have k := (testM_ok full (v.map (fun a => Test.symbol a))).2
  rw [List.length_map] at k
  simp only [Bill.each_val,Bill.one,(testM_ok full _).1,(Rows.guess_ok full _).1,
    (Test.guess_ok full _ _).1,List.length_map]
  exact ⟨trivial,by omega⟩

theorem counted (full : Belt.Solid n X) :
    MDFlow.Bip.Card (fun v => (guess n (Output.entries n X) v).val=true)
      (Manhattan n X) := by
  have e : (fun v => (guess n (Output.entries n X) v).val=true)=
      (fun v => (Rows.guess n (Output.entries n X) v).val=true) :=
    funext (fun v => propext (guess_ok full v).1)
  rw [e]
  exact Rows.counted full

#print axioms play_ok
#print axioms testM_ok
#print axioms guess_ok
#print axioms counted


end MDBudget.Raster
