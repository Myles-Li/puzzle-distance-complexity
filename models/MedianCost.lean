-- SPDX-License-Identifier: MIT
-- 曼哈顿和上界。到中线的双倍距离对两端求和，每根轴给出精确的奇偶修正。
import models.UnitCost
namespace Freight
open SlideCore SharedLine SharedGrid
variable {n k m P : Nat} {A : Board} {a : Cell}

theorem split_total (n m : Nat) (f : Nat → Nat) :
    total (n+m) f = total n f + total m (fun j => f (n+j)) := by
  induction m with
  | zero => simp [total]
  | succ m ih => rw [Nat.add_succ,total,ih,total,Nat.add_assoc]

theorem split_rows (m n : Nat) (w : Cell → Nat) :
    total (m*n) (fun i => w (square n i)) = total m (fun i => total n (fun j => w (i,j))) := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    rw [Nat.succ_mul,split_total,ih,total]
    apply congrArg (fun x => total m (fun i => total n (fun j => w (i,j))) + x)
    apply total_change
    intro j hj
    change w (square n (block n m j))=w (m,j)
    rw [square,bdiv hj,bmod hj]

def rad (n x : Nat) := 2*x-(n-1) + (n-1-2*x)
def rad2 (n : Nat) (p : Cell) := rad n p.1 + rad n p.2

theorem sum_rad (n : Nat) : 2*total n (rad n) + n%2 = n*n := by
  induction n using Nat.strongInductionOn with
  | ind n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
        by_cases z : n=0
        · subst n; rfl
        have h := ih n (by omega)
        have shift : (fun i => rad (n+2) (i+1))=rad n := by
          funext i
          unfold rad; omega
        rw [total_shift,shift,total]
        have end0 : rad (n+2) 0=n+1 := by unfold rad; omega
        have end1 : rad n n=n+1 := by unfold rad; omega
        rw [end0,end1]
        simp only [Nat.succ_mul,Nat.mul_succ]
        omega

theorem sum_rad2 (n : Nat) : Whole n (rad2 n) + n*(n%2)=n*n*n := by
  have row (i : Nat) :
      total n (fun j => rad2 n (i,j)) = n*rad n i + total n (rad n) := by
    change total n (fun j => rad n i + rad n j) = _
    rw [total_add,total_const]
  unfold Whole
  rw [split_rows]
  simp only [row]
  rw [total_add,total_mul,total_const]
  change n*total n (rad n) + n*total n (rad n) + n*(n%2)=n*n*n
  have h := congrArg (n * ·) (sum_rad n)
  dsimp only at h
  rw [Nat.mul_add,Nat.mul_left_comm n 2,← Nat.mul_assoc n n n] at h
  omega

theorem double_dist (n : Nat) (p q : Cell) : 2*dist p q ≤ rad2 n p + rad2 n q := by
  have one (x y : Nat) : 2*((x-y)+(y-x)) ≤ rad n x+rad n y := by unfold rad; omega
  have r := one p.1 q.1
  have c := one p.2 q.2
  unfold dist rad2
  omega

theorem map_whole (a : IsBoard n A) (w : Cell → Nat) :
    Whole n (fun p => w (A p)) ≤ Whole n w := by
  let f := fun i => A (square n i)
  have d : Sep (n*n) f := fun i j hi hj e =>
    square_sep _ i j hi hj (a.inj _ _ (square_inside hi) (square_inside hj) e)
  exact below_whole d (fun i hi => a.valid _ (square_inside hi)) w

theorem mass_ceiling (a : IsBoard n A) : mass n A + n*(n%2) ≤ n^3 := by
  have m := total_mono (n*n) (f:=fun i => 2*dist (square n i) (A (square n i)))
    (g:=fun i => rad2 n (square n i) + rad2 n (A (square n i)))
    (fun i _ => double_dist n _ _)
  rw [total_mul,total_add] at m
  change 2*mass n A ≤ Whole n (rad2 n) + Whole n (fun p => rad2 n (A p)) at m
  have ma := map_whole a (rad2 n)
  have r := sum_rad2 n
  rw [Nat.pow_succ,Nat.pow_two]
  omega

theorem md_ceiling (p : IsBoard n A) (a : Cell) : md n A a + n*(n%2) ≤ n^3 := by
  have e : md n A a ≤ mass n A := by
    apply total_mono
    intro i _
    dsimp only; split <;> omega
  have := mass_ceiling p
  omega

theorem diameter_upper (place : Placement P) (h : Root n k) (d : MaxGoal n m) :
    m + n*(n%2) ≤ n^3 + overhead P*(n*n*k) := by
  obtain ⟨A,a,best⟩ := d.2
  have := md_ceiling (of_sol best.1) a
  have := best_bounds place h best
  omega

#print axioms md_ceiling
#print axioms diameter_upper
end Freight


