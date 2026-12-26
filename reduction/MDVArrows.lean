-- SPDX-License-Identifier: MIT
import MDVScript
/-!
将物理步字转为通常的上、下、左、右空格方向。
这里方向按真实盘上的行列坐标读，包含实际旋转恢复，
从任意固定初盘出发也能按方向唯一复原步字。
-/
namespace MDJoin.Arrow
open MDVisit ClearRows Parking Belt.Reversed
set_option maxHeartbeats 1400000

inductive Dir where
  | up | down | left | right
  deriving DecidableEq, Repr

def next (p : Cell) : Dir → Cell
  | .up => (p.1-1,p.2)
  | .down => (p.1+1,p.2)
  | .left => (p.1,p.2-1)
  | .right => (p.1,p.2+1)

def read (p q : Cell) : Dir :=
  if q.1<p.1 then .up else if p.1<q.1 then .down else if q.2<p.2 then .left else .right

theorem read_next (p : Cell) (d : Dir) : read p (next p d)=d := by
  cases d <;> simp [read,next] <;> repeat (first | rfl | split | omega)

theorem next_read {p q : Cell} (h : Adj p q) : next p (read p q)=q := by
  unfold read
  unfold Adj at h
  split
  · apply Prod.ext <;> simp only [next] <;> omega
  split
  · apply Prod.ext <;> simp only [next] <;> omega
  split <;> apply Prod.ext <;> simp only [next] <;> omega

def toList (n : Nat) (w : Word) : List Dir :=
  w.map (fun e => read (turn n e.1) (turn n e.2))

def ofList (n : Nat) (p : Cell) : List Dir → Word
  | [] => []
  | d::ds => (turn n p,turn n (next p d))::ofList n (next p d) ds

inductive Moves (n : Nat) : Normal n → List Dir → Normal n → Prop
  | nil {X} : Moves n X [] X
  | step {X Y Z d ds} (edge : RealEdge n X Y)
      (key : next X.2 d=Y.2) (tail : Moves n Y ds Z) : Moves n X (d::ds) Z

variable {n : Nat} {X Y Z : Normal n} {w : Word} {ds : List Dir}

theorem to_length (n : Nat) (w : Word) : (toList n w).length=w.length := List.length_map _ _

theorem of_length (n : Nat) (p : Cell) (ds : List Dir) : (ofList n p ds).length=ds.length := by
  induction ds generalizing p with
  | nil => rfl
  | cons d ds ih => rw [ofList,List.length_cons,List.length_cons,ih]

theorem to_of (n : Nat) (p : Cell) (ds : List Dir) : toList n (ofList n p ds)=ds := by
  induction ds generalizing p with
  | nil => rfl
  | cons d ds ih =>
    change read (turn n (turn n p)) (turn n (turn n (next p d))) ::
      toList n (ofList n (next p d) ds)=_
    rw [turn_twice,turn_twice,read_next,ih]

theorem encode (h : Follows n X w Z) :
    Moves n X (toList n w) Z ∧ ofList n X.2 (toList n w)=w := by
  induction h with
  | nil => exact ⟨.nil,rfl⟩
  | @cons X Y Z x y w edge start stop _ ih =>
    change Moves n X (read (turn n x) (turn n y)::toList n w) Z ∧
      ofList n X.2 (read (turn n x) (turn n y)::toList n w) = (x,y)::w
    rw [←start,←stop]
    have ok := next_read edge.2.2.1
    refine ⟨.step edge ok ih.1,?_⟩
    rw [ofList,ok,ih.2,start,stop,turn_twice,turn_twice]

theorem decode (h : Moves n X ds Z) : Follows n X (ofList n X.2 ds) Z := by
  induction h with
  | nil => exact .nil
  | step edge key _ ih =>
    rw [ofList,key]
    exact .cons edge (turn_twice _ _).symm (turn_twice _ _).symm ih

theorem moves_iff : Moves n X ds Z ↔ Follows n X (ofList n X.2 ds) Z := by
  refine ⟨decode,fun h => ?_⟩
  have run := (encode h).1
  rwa [to_of] at run

theorem target_unique {W : Normal n} (a : Moves n X ds Z) (b : Moves n X ds W) : Z=W := by
  induction a generalizing W with
  | nil => cases b; rfl
  | @step X Y _ _ _ edge key _ ih =>
    cases b with
    | @step _ Y' _ _ _ edge' key' tail =>
      have eq := key.symm.trans key'
      have all : Y=Y' := Prod.ext (by rw [edge.2.2.2.1,edge'.2.2.2.1,eq]) eq
      subst Y'
      exact ih tail

#print axioms encode
#print axioms decode
#print axioms target_unique

end MDJoin.Arrow
