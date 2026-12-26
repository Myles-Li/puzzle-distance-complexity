-- SPDX-License-Identifier: MIT
import MDVArrows
/-!
给定标准滑块初盘，只按真实方向串核验终点。对每张牌独立扫描一次
方向串，避免重复求值由一长串交换组成的位置函数。
-/
namespace MDJoin.Arrow
open MDVisit ClearRows Parking Belt.Reversed
set_option maxHeartbeats 1200000

def carry (hole atTile : Cell) : List Dir → Cell
  | [] => atTile
  | d::ds =>
    let dst := next hole d
    carry dst (if atTile=dst then hole else atTile) ds

def insideB (n : Nat) (p : Cell) :=
  decide (1≤p.1 ∧ p.1≤n ∧ 1≤p.2 ∧ p.2≤n)

def homeward (n : Nat) (p : Cell) : List Dir → Bool
  | [] => decide (p=((n:Int),(n:Int)))
  | d::ds => insideB n (next p d) && homeward n (next p d) ds

def verify (n : Nat) (X : Normal n) (ds : List Dir) :=
  homeward n X.2 ds && (Geo.labels n).all (fun i => decide (carry X.2 (X.1 i) ds=cell n i))

theorem adjacent (p : Cell) (d : Dir) : Adj p (next p d) := by
  cases d <;> simp [Adj,next]

variable {n : Nat} {X Y : Normal n} {ds : List Dir} {d : Dir}

theorem verify_base (n : Nat) (X : Normal n) :
    verify n X []=true ↔ X=rowGoal n := by
  simp only [verify,homeward,carry,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · rintro ⟨a,b⟩
    exact Prod.ext (funext (fun i => b i (Geo.complete_labels n i))) a
  rintro rfl
  exact ⟨rfl,fun _ _ => rfl⟩

theorem verify_step (n : Nat) (X : Normal n) (d : Dir) (ds : List Dir) :
    verify n X (d::ds)=true ↔ InBoard n (next X.2 d) ∧
      verify n (Belt.next X (next X.2 d)) ds=true := by
  simp only [verify,homeward,insideB,Bool.and_eq_true,decide_eq_true_eq,
    carry,Belt.next,scatter,InBoard,and_assoc]

theorem verify_iff (ok : Belt.Solid n X) :
    verify n X ds=true ↔ Moves n X ds (rowGoal n) := by
  induction ds generalizing X with
  | nil =>
    rw [verify_base]
    exact ⟨by rintro rfl;exact .nil,fun m => by cases m; rfl⟩
  | cons d ds ih =>
    rw [verify_step]
    constructor
    · rintro ⟨inside,tail⟩
      obtain ⟨edge,full⟩ := ok.take inside (adjacent _ _)
      exact .step edge rfl ((ih full).mp tail)
    intro path
    cases path with
    | @step _ Y _ _ _ edge key tail =>
      have fit : InBoard n (next X.2 d) := key.symm ▸ edge.2.1
      have h : Y=Belt.next X (next X.2 d) := by
        rw [key]
        exact Prod.ext edge.2.2.2.1 rfl
      subst Y
      exact ⟨fit,(ih (ok.take fit (adjacent _ _)).2).mpr tail⟩



/-- 计时对象为逐个标签读取的方向项与停止项。假设输入已按标签给位置。 -/
def scan (p q : Cell) : List Dir → Tape.Meter Cell
  | [] => ⟨q,1⟩
  | d::ds =>
    let dst := next p d
    let t := scan dst (if q=dst then p else q) ds
    ⟨t.out,t.time+1⟩

def blank (n : Nat) (p : Cell) : List Dir → Tape.Meter Bool
  | [] => ⟨decide (p=((n:Int),(n:Int))),1⟩
  | d::ds =>
    let t := blank n (next p d) ds
    ⟨insideB n (next p d) && t.out,t.time+1⟩

def table (n : Nat) (X : Normal n) (ds : List Dir) :
    List (Number n) → Tape.Meter Bool
  | [] => blank n X.2 ds
  | i::is =>
    let r := table n X ds is
    let k := scan X.2 (X.1 i) ds
    ⟨decide (k.out=cell n i) && r.out,r.time+k.time+1⟩

theorem scan_ok (p q : Cell) (ds : List Dir) :
    (scan p q ds).out=carry p q ds ∧ (scan p q ds).time=ds.length+1 := by
  induction ds generalizing p q with
  | nil => exact ⟨rfl,rfl⟩
  | cons d ds ih =>
    simp only [scan,carry,List.length_cons,(ih _ _).1,(ih _ _).2,and_self]

theorem blank_ok (n : Nat) (p : Cell) (ds : List Dir) :
    (blank n p ds).out=homeward n p ds ∧ (blank n p ds).time=ds.length+1 := by
  induction ds generalizing p with
  | nil => exact ⟨rfl,rfl⟩
  | cons d ds ih =>
    simp only [blank,homeward,List.length_cons,(ih _).1,(ih _).2,and_self]

theorem table_ok (n : Nat) (X : Normal n) (ds : List Dir) (is : List (Number n)) :
    (table n X ds is).out=(homeward n X.2 ds &&
      is.all (fun i => decide (carry X.2 (X.1 i) ds=cell n i))) ∧
    (table n X ds is).time = ds.length + 1 + is.length * (ds.length + 2) := by
  induction is with
  | nil => simp [table,(blank_ok _ _ _).1,(blank_ok _ _ _).2]
  | cons i is ih =>
    simp only [table,ih.1,ih.2,List.length_cons,List.all_cons,(scan_ok _ _ _).1,
      (scan_ok _ _ _).2,Nat.succ_mul]
    constructor
    · simp [Bool.and_assoc,Bool.and_left_comm]
    omega

theorem timed (full : Belt.Solid n X) (ds : List Dir) :
    let r := table n X ds (Geo.labels n)
    (r.out=true ↔ Moves n X ds (rowGoal n)) ∧
    r.time=ds.length+1+(n*n-1)*(ds.length+2) := by
  obtain ⟨eq,time⟩ := table_ok n X ds (Geo.labels n)
  rw [Geo.labels,Belt.index_size] at time
  exact ⟨by rw [←verify_iff full];exact congrArg (·=true) eq ▸ Iff.rfl,time⟩

#print axioms verify_iff
#print axioms timed

end MDJoin.Arrow
