/-
SPDX-License-Identifier: MIT
每拍两圈的内区等效动作。交换槽位置用静止行左列的集合 P 表达，
相邻槽间距至少四列。所有行列从一开始，槽号从零开始。
-/
import GeoFlow
namespace Geo
set_option maxHeartbeats 900000
open Classical
variable {q : Nat}

structure Perm (q : Nat) where
  to : Fin q → Fin q
  back : Fin q → Fin q
  left : ∀ i, back (to i) = i
  right : ∀ j, to (back j) = j

def marks (q : Nat) (p : Perm q) (base : Int) (t : Nat) (d : Int) :=
  ∃ i : Fin q, (t:Int)=2*(q:Int)+2*((i.val:Int)-((p.to i).val:Int)) ∧
    d=base+4*((p.to i).val:Int)

noncomputable def exchange (X Y : Int) (P : Int → Prop) : Flow := fun z =>
  if z.1=X then
    if P (z.2-1) ∨ P (z.2-2) then ⟨(Y,z.2-1),2⟩ else ⟨(X,z.2-2),2⟩
  else if z.1=Y ∧ (P z.2 ∨ P (z.2-1)) then ⟨(X,z.2-1),2⟩ else ⟨z,0⟩

def passes (f : Nat → Flow) : Nat → Flow
  | 0 => unit
  | k+1 => compose (passes f k) (f k)

noncomputable def stage (X Y base : Int) (p : Perm q) (k : Nat) : Flow :=
  passes (fun t => exchange X Y (marks q p base t)) k

noncomputable def plain (X Y : Int) (k : Nat) : Flow :=
  passes (fun _ => exchange X Y (fun _ => False)) k

noncomputable def stageOne (a : Int) (p : Perm q) : Flow :=
  stage (a+1) (a+2) (140*(q:Int)) p (4*q)

noncomputable def stageTwo (a : Int) (p : Perm q) : Flow :=
  compose (compose (compose
    (stage (a+1) a (132*(q:Int)) p (4*q))
    (stage (a+3) (a+2) (140*(q:Int)) p (4*q)))
    (plain (a+2) (a+1) (8*q)))
    (stage (a+1) (a+2) (124*(q:Int)) p (4*q))

theorem Perm.injective (p : Perm q) {i j : Fin q} (h : p.to i=p.to j) : i=j := by
  have e := congrArg p.back h
  rwa [p.left,p.left] at e

theorem marks_bound (p : Perm q) {base d : Int} {t : Nat} (h : marks q p base t d) :
    base≤d ∧ d+4≤base+4*(q:Int) ∧ 2≤t ∧ t+2≤4*q := by
  obtain ⟨i,atT,slot⟩ := h
  have := i.isLt
  have := (p.to i).isLt
  omega

theorem marks_gap (p : Perm q) {base d e : Int} {t : Nat}
    (hd : marks q p base t d) (he : marks q p base t e) (lt : d<e) : d+4≤e := by
  obtain ⟨i,_,a⟩ := hd
  obtain ⟨j,_,b⟩ := he
  omega

end Geo
