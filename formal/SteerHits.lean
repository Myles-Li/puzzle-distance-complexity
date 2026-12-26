-- SPDX-License-Identifier: MIT
-- 每锁定一个位置，未放好牌数减去所选标志，已锁定的命中数加上两个标志的乘积。
import SteerParity
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
namespace BoardSpread.Steer
open SharedLine SlideCore ExactShift Freight SharedGrid SampleFlux

variable {n r i : Nat}

theorem only_at (hi : i<r) (c : Nat) :
    total r (fun j => if j=i then c else 0) = c := by
  have e := total_mul r c (fun j => if j=i then 1 else 0)
  simp only [one_cell,if_pos hi,Nat.mul_one] at e
  refine Eq.trans (total_change r ?_) e
  intro j _
  split <;> simp

def source (n : Nat) (s : Cut) (j : Nat) := bit (s.src (Freight.square n j))
def color (n : Nat) (s : Cut) (A : Board) (j : Nat) := s.dst (A (Freight.square n j))
def mark (n : Nat) (s : Cut) (A : Board) (j : Nat) := bit (color n s A j)
def left (n : Nat) (s : Cut) (A : Board) (r : Nat) := total r (mark n s A)
def fixed (n : Nat) (s : Cut) (A : Board) (r : Nat) :=
  total (n*n) (fun j => if r≤j then source n s j * mark n s A j else 0)

theorem at_end (n : Nat) (s : Cut) (A : Board) :
    fixed n s A 0=s.count n A := by
  apply total_change
  intro j hj
  simp only [Nat.zero_le,if_true,source,mark,color,SampleFlux.both,Cut.srcBits,image,hj]
  cases s.src (Freight.square n j) <;> cases s.dst (A (Freight.square n j)) <;> rfl

theorem apart {j k : Nat} (jok : j<n*n) (kok : k<n*n) (e : j≠k) :
    Freight.square n j≠Freight.square n k :=
  fun h => e (square_sep _ _ _ jok kok h)

theorem lose (s : Cut) (A : Board) (h : r<n*n) (hi : i<r+1) :
    left n s (take n r i A) r=left n s A (r+1)-mark n s A i := by
  have eq : left n s (take n r i A) r+mark n s A i=left n s A (r+1) := by
    rw [left,left,total]
    by_cases h0 : i=r
    · subst i
      refine congrArg (fun a => a+mark n s A r) (total_change _ ?_)
      intro j hj
      have ne := apart (Nat.lt_trans hj h) h (Nat.ne_of_lt hj)
      simp only [mark,color,take,swap,exchange,if_neg ne]
    have u := only_at (show i<r by omega) (mark n s A i)
    have v := only_at (show i<r by omega) (mark n s A r)
    refine Eq.trans (congrArg (fun a => total r (mark n s (take n r i A))+a) u.symm) ?_
    refine Eq.trans ?_ (congrArg (fun a => total r (mark n s A)+a) v)
    dsimp only
    rw [←total_add,←total_add]
    apply total_change
    intro j hj
    have ne := apart (Nat.lt_trans hj h) h (Nat.ne_of_lt hj)
    by_cases b : j=i
    · subst j
      simp only [mark,color,take,swap,exchange,if_neg ne,if_true]
      exact Nat.add_comm _ _
    have diff := apart (Nat.lt_trans hj h) (show i<n*n by omega) b
    simp only [mark,color,take,swap,exchange,if_neg ne,if_neg diff,if_neg b]
  omega

theorem gain (s : Cut) (A : Board) (h : r<n*n) (hi : i<r+1) :
    fixed n s (take n r i A) r=fixed n s A (r+1)+source n s r*mark n s A i := by
  rw [fixed,fixed,←only_at h (source n s r*mark n s A i),←total_add]
  apply total_change
  intro j hj
  by_cases b : j=r
  · subst j
    simp [mark,color,take,swap,exchange,show ¬r+1≤r by omega]
  have ne := apart hj h b
  by_cases v : r≤j
  · have other := apart hj (show i<n*n by omega) (show j≠i by omega)
    simp [mark,color,take,swap,exchange,ne,other,b,v,show r+1≤j by omega]
  simp [v,b,show ¬r+1≤j by omega]

#print axioms at_end
#print axioms lose
#print axioms gain
end BoardSpread.Steer

