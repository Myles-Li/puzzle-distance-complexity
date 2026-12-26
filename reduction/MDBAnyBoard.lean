-- SPDX-License-Identifier: MIT
import MDBPassageResult
import MDWeightedWords
/-!
任意初始空格。先验证每格及终点，再从实际空格扫描指定格边。
对每个长度和每个真值，证明加权机的一行恰好按实际方向串计数。
-/
namespace MDBudget.AnyBoard
open MDVisit MDJoin MDJoin.Arrow Belt.Reversed MDFlow.Bip Weighted
open DirectedTRVB MDFlow
set_option maxHeartbeats 1400000
set_option maxRecDepth 4800

def trial (n : Nat) (a : Array Nat) (x y : Cell) (v : List Sym) : Bill (Option Bool) :=
  let g := Raster.parse n a
  let z := Raster.accept n a (some v.length) v
  let u := Bill.each (fun t => Bill.one (Test.symbol t)) v
  let hit := Passage.scan x y ((g.val.map Prod.snd).getD (n,n)) u.val
  ⟨if z.val then some hit.val else none,g.time+z.time+u.time+hit.time+v.length+4⟩

def test (n : Nat) (a : Array Nat) (x y : Cell) : Check :=
  fun v => (trial n a x y v).val

theorem band (n : Nat) (a : Array Nat) (x y : Cell) (v : List Sym) :
    (trial n a x y v).time≤26*a.size+13*v.length+31 := by
  have g := Raster.parse_time n a
  have p := Raster.accept_time n a (some v.length) v
  have u := Bill.each_uniform (fun t => Bill.one (Test.symbol t)) v 1 (fun _ _ => rfl)
  simp only [trial,u,(Passage.scan_ok n _ _ _ _).2,Bill.each_val,List.length_map]
  omega

variable {n : Nat} {a : Array Nat} {X : Normal n} (h : Belt.Solid n X) (p : Raster.Packed n X a)
  (x y : Cell)

def uses (X : Normal n) (x y : Cell) (ds : List Dir) :=
  (Passage.scan x y X.2 ds).val

theorem judge (b : Bool) (ds : List Dir) :
    test n a x y (ds.map Test.bits)=some b ↔ Moves n X ds (rowGoal n) ∧ uses X x y ds=b := by
  have eq := Raster.parse_ok.mpr ⟨h,p⟩
  have w := Raster.accepted h p (some ds.length) (ds.map Test.bits)
  simp [Raster.wanted,List.map_map,Function.comp_def,Test.bits_ok] at w
  simp only [test,trial,eq,Option.map,Option.getD,Bill.each_val,Bill.one,
    List.length_map,w,Raster.wanted,List.map_map,Function.comp_def,Test.bits_ok,
    List.map_id,uses]
  split <;> simp_all

theorem malformed (bad : ¬∃ X,Belt.Solid n X ∧ Raster.Packed n X a) (v : List Sym) :
    test n a x y v=none := by
  have w : (Raster.parse n a).val=none := by
    cases e : (Raster.parse n a).val with
    | none => rfl
    | some z => exact False.elim (bad ⟨z,Raster.parse_ok.mp e⟩)
  simp [test,trial,Raster.accept,Bill.bind,(Raster.check_false w _ _).1]

theorem words (k : Nat) (f : Check) :
    row k 0 f=(strings k).map (fun ds => f (ds.map Test.bits)) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [row,strings]
    simp only [Weighted.four,ih,alphabet,gather,List.map_append,List.map_nil,List.append_nil,
      List.map_map,Function.comp_def,List.map_cons,Test.bits,List.append_assoc]

def pick (b : Bool) (z : Digits.Tally) := if b then z.1 else z.2

theorem kept (f : List Dir → Option Bool) (k : Nat) (b : Bool) :
    Card (fun ds => ds.length=k ∧ f ds=some b)
      (pick b (tally ((strings k).map f))) := by
  let ok := fun ds => decide (f ds=some b)
  refine ⟨_,apart_keep (strings_clean k) ok,?_,?_⟩
  · intro ds
    simp only [List.mem_filter,strings_iff,ok,decide_eq_true_eq]
  generalize strings k=xs
  induction xs with
  | nil => cases b <;> rfl
  | cons d ds ih =>
    simp only [List.filter_cons,List.map_cons,ok,decide_eq_true_eq] at *
    rcases f d with _|(_|_) <;> cases b <;>
      simp [tally,pick,ih] at *

def score (n : Nat) (a : Array Nat) (x y : Cell) (k : Nat) :=
  tally (row k 0 (test n a x y))

theorem genuine (k : Nat) (b : Bool) :
    Card (fun ds => Moves n X ds (rowGoal n) ∧ ds.length=k ∧ uses X x y ds=b)
      (pick b (score n a x y k)) := by
  have eq :
      (fun ds => Moves n X ds (rowGoal n) ∧ ds.length=k ∧ uses X x y ds=b)=
      (fun ds : List Dir => ds.length=k ∧ test n a x y (ds.map Test.bits)=some b) := by
    funext ds
    apply propext
    rw [judge h p]
    exact and_left_comm
  rw [eq,score,words]
  exact kept (fun ds => test n a x y (ds.map Test.bits)) k b

#print axioms band
#print axioms judge
#print axioms genuine
end MDBudget.AnyBoard
