-- 单轴绝对差求和和角点空格修正。等式均保留整数分母。
import sparse.BoardMarginal
import models.MedianCost
namespace SampleFlux
open Freight SharedLine SlideCore SlideCore.Finishing ExactShift

def row (n i : Nat) := total n (gap i)
def line (n : Nat) := total n (row n)
def allSum (n : Nat) := Whole n (fun x => Whole n (dist x))
def nonBlank (n : Nat) (p q : Cell) := if q=corner n then 0 else dist p q
def cellsSum (n : Nat) := Whole n (fun x => Whole n (nonBlank n x))

theorem row_end (n : Nat) : 2*row n n=n*(n+1) := by
  have t : total n (fun i => gap n i + gap n (n-1-i)) = total n (fun _ => n+1) := by
    apply total_change
    intro i hi;unfold gap;omega
  rw [total_add,total_reverse n (gap n),total_const] at t
  rw [Nat.two_mul]
  exact t

theorem line_step (n : Nat) : line (n+1)=line n+n*(n+1) := by
  have earlier (i : Nat) : row (n+1) i=row n i + gap n i := by
    rw [row,total,row]
    unfold gap
    omega
  unfold line
  rw [total]
  have last := earlier n
  rw [last,show gap n n=0 by simp [gap],Nat.add_zero]
  have g := total_change n (fun i _ => earlier i)
  rw [g,total_add,←row_end]
  change total n (row n) + row n n + row n n = _
  omega

theorem line_exact (n : Nat) : 3*line n+n=n*n*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [line_step]
    simp only [Nat.mul_succ,Nat.succ_mul,Nat.add_mul]
    omega

theorem pair_axis (n : Nat) (f : Nat → Nat) :
    Whole n (fun x => f x.1 + f x.2) = n*total n f + n*total n f := by
  unfold Whole
  rw [split_rows n n (fun x : Cell => f x.1 + f x.2)]
  change total n (fun i => total n (fun j => f i + f j)) = _
  simp only [total_add,total_const,total_mul]

theorem all_dist (n : Nat) : allSum n=n*(n*line n)+n*(n*line n) := by
  have e (x : Cell) : Whole n (dist x) = n*row n x.1 + n*row n x.2 := by
    unfold Whole
    rw [split_rows]
    have r : ∀ i j, dist x (i,j) = gap x.1 i + gap x.2 j := by
      intro i j;unfold dist gap;omega
    simp only [r,total_add,total_const,total_mul]
    rfl
  unfold allSum
  rw [show (fun x => Whole n (dist x)) = (fun x : Cell => n*row n x.1+n*row n x.2)
    by funext x;exact e x]
  rw [pair_axis n (fun i => n*row n i),total_mul]
  rfl

theorem corner_sum (n : Nat) :
    Whole n (fun x => dist x (corner n)) = n*n*(n-1) := by
  let f := fun i => n-1-i
  have s : total n (fun i => f i + f (n-1-i)) = total n (fun _ => n-1) := by
    apply total_change;intro i hi;dsimp only [f];omega
  rw [total_add,total_reverse n f,total_const] at s
  have pair : Whole n (fun x => dist x (corner n)) =
      Whole n (fun x => f x.1+f x.2) := by
    apply total_change
    intro i hi
    have e := square_inside hi
    unfold inside at e
    dsimp only [f,corner,dist];omega
  rw [pair,pair_axis,←Nat.mul_add,s,Nat.mul_assoc]

theorem drop_blank (hn : 5≤n) :
    cellsSum n + n*n*(n-1) = allSum n := by
  rw [←corner_sum,cellsSum,allSum]
  have r (x : Cell) : Whole n (nonBlank n x) + dist x (corner n) = Whole n (dist x) := by
    have q := whole_spot (at_goal hn) (dist x (corner n))
    unfold Whole at q ⊢
    rw [←q,←total_add]
    apply total_change
    intro i _
    unfold nonBlank
    split
    · rename_i e;rw [e];simp
    · rename_i e;simp [e]
  unfold Whole
  rw [←total_add]
  apply total_change
  intro i _
  exact r _

theorem dist_exact (hn : 5≤n) :
    3*cellsSum n+(n*n)*(2*n+3*(n-1))=(n*n)*(2*(n^3)) := by
  have h := congrArg (fun u => 3*u) (drop_blank hn)
  dsimp only at h
  rw [all_dist,Nat.mul_add,Nat.mul_add,Nat.mul_left_comm 3 n,Nat.mul_left_comm 3 n] at h
  have g := congrArg (fun u => n*(n*u)) (line_exact n)
  dsimp only at g
  rw [Nat.mul_add,Nat.mul_add] at g
  rw [Nat.mul_add _ (2*n),Nat.mul_left_comm (n*n) 2,Nat.mul_left_comm (n*n) 3,
    Nat.mul_left_comm (n*n) 2,Nat.pow_succ,Nat.pow_two]
  simp only [Nat.mul_assoc] at h g ⊢
  omega

#print axioms dist_exact
end SampleFlux
