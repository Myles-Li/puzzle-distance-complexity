/-
SPDX-License-Identifier: MIT
中央行牌的竖直曼哈顿和。以中央两行为第零层，每向外一层增加两格。
-/
import Measures
open ClearRows Parking
namespace OptimalSearch.Sliding.Hard
set_option maxHeartbeats 950000
variable {n p : Nat}

def core (n : Nat) := (labels n).filter (center n)

theorem central (i : Tile n) (hi : i∈core n) :
    (n:Int)/4 < i.val.1 ∧ i.val.1 ≤ 3*((n:Int)/4) :=
  of_decide_eq_true (filt_mem hi).2

theorem central_count (h : Size n p) :
    2*(core n).length≤n*n ∧ n*n≤2*(core n).length+2 := by
  have hn := h.large
  have eq := h.mult
  have ok := start_ok (n:=n) (by omega)
  have a := strip_cap ok (labels_distinct n) true (((n/4:Nat):Int)+1) (n/2)
  have b := strip_floor ok (labels_distinct n) (labels_size (by omega)) true (n/4) (n/2) (by omega)
  have same : strip (start n) true (((n/4:Nat):Int)+1) (n/2) = center n := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp [strip,start,mainAxis,center]
    omega
  have two := congrArg (fun z => n*z) (show 2*(n/2)=n by omega)
  dsimp only at two
  rw [Nat.mul_left_comm n 2] at two
  rw [same] at a b
  unfold core
  unfold num at a b
  omega

theorem center_data (h : Size n p) {i : Tile n} (hi : i∈core n) :
    (goal n p).1 i=((n:Int)+1-i.val.1,tau n i.val.2) := by
  have hp := h.bands
  have eq := h.mult
  have data := central i hi
  have dis : special p i.val.1=false := by
    simp only [special,decide_eq_false_iff_not]; omega
  simp only [goal,send,dis,Bool.false_eq_true,↓reduceIte,sigma]
  repeat' first | split | apply Prod.ext <;> dsimp only <;> omega

def depth (n : Nat) (i : Tile n) : Nat :=
  let k := (n:Int)/2
  if i.val.1≤k then (k-i.val.1).natAbs else (i.val.1-k-1).natAbs

theorem central_step (h : Size n p) {j : Nat} (hj : j+1≤n/4) :
    num (core n) (tall (depth n) j) + 2*(n*(j+1)) ≤ 2*(n*(n/4)) := by
  have hn := h.large
  have eq := h.mult
  let w := n/4-(j+1)
  let a := (n:Int)/4+1
  let b := (n:Int)/2+j+2
  have cap := strip_cap (start_ok (n:=n) (by omega)) (filt_distinct (center n) (labels_distinct n))
    true
  have top := cap a w
  have bot := cap b w
  have both : num (core n) (tall (depth n) j) ≤
      num (core n) (strip (start n) true a w) + num (core n) (strip (start n) true b w) := by
    apply num_cover
    intro i hi ht
    have inp := central i hi
    simp only [tall,depth,decide_eq_true_eq] at ht
    simp only [strip,mainAxis,start,decide_eq_true_eq,↓reduceIte,a,b,w]
    split at ht <;> omega
  have count := congrArg (fun z => n*z) (show w+(j+1)=n/4 from Nat.sub_add_cancel hj)
  dsimp only at count
  rw [Nat.mul_add] at count
  unfold core at *
  omega

theorem central_lift (h : Size n p) (j : Nat) (hj : j≤n/4) :
    total ((core n).map (trunc (depth n) j))+n*j*(j+1) ≤ 2*(n*(n/4))*j := by
  induction j with
  | zero =>
    have hz (i : Tile n) : trunc (depth n) 0 i=0 := by simp [trunc]
    simp [total_nil _ _ hz]
  | succ j ih =>
    have haveSum := ih (by omega)
    have bound := central_step h hj
    rw [trunc_next,Nat.mul_succ (2*(n*(n/4)))]
    simp only [Nat.mul_succ,Nat.add_mul] at haveSum bound ⊢
    omega

theorem central_cost (h : Size n p) :
    8*total ((core n).map (mdV (start n) (goal n p))) ≤ n*n*n := by
  have eq := h.mult
  have step (i : Tile n) (hi : i∈core n) :
      mdV (start n) (goal n p) i =
      trunc (depth n) (n/4) i + trunc (depth n) (n/4) i + 1 := by
    have := central i hi
    unfold mdV
    rw [center_data h hi]
    simp only [start,trunc,depth]
    split <;> omega
  have cost := total_eq_on step
  rw [total_add,total_add] at cost
  have one (l : List (Tile n)) : total (l.map (fun _ => 1))=l.length := by
    induction l with
    | nil => rfl
    | cons _ l ih => simp [total,ih,Nat.add_comm]
  rw [one] at cost
  change total ((core n).map (mdV (start n) (goal n p))) =
    total ((core n).map (trunc (depth n) (n/4))) +
      total ((core n).map (trunc (depth n) (n/4))) + (core n).length at cost
  have layer := central_lift h (n/4) (Nat.le_refl _)
  rw [Nat.mul_succ,Nat.mul_assoc 2] at layer
  have first := congrArg (fun z => n*z) (show 4*(n/4)=n by omega)
  dsimp only at first
  rw [Nat.mul_left_comm n 4] at first
  have second := congrArg (fun z => n*(n/4)*z) (show 4*(n/4)=n by omega)
  dsimp only at second
  rw [Nat.mul_left_comm _ 4] at second
  have third := congrArg (fun z => z*n) first
  dsimp only at third
  rw [Nat.mul_assoc 4] at third
  have cnt := (central_count h).1
  omega

#print axioms central_count
#print axioms center_data
#print axioms central_cost
end OptimalSearch.Sliding.Hard
