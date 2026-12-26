/- SPDX-License-Identifier: MIT
   两轴各自未跟踪预算的具体下界。-/
import TotalPay
open ClearRows OptimalSearch
namespace Parking
set_option maxHeartbeats 1800000
variable {T : Type} {n : Int} {s t u : Board T} {z w y : Pos}
variable {v v' h h' : Cost T} {a b : Nat}

theorem filt_count (xs : List T) (f : T → Bool) :
    (xs.filter f).length+(xs.filter (fun i => !(f i))).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    cases e : f i <;> simp [List.filter,e] <;> omega

theorem subset_len (xs ys : List T) (dist : Distinct xs) (sub : ∀ i, i∈xs → i∈ys) :
    xs.length≤ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons i xs ih =>
    have hx : i∉xs ∧ Distinct xs := dist
    obtain ⟨rest,len,take⟩ := shorten (sub i (by simp))
    have h := ih rest hx.2 (by
      intro j hj
      exact take j (sub j (List.mem_cons_of_mem _ hj)) (by intro e; subst j; exact hx.1 hj))
    rw [List.length_cons]; omega

variable [DecidableEq T]
theorem untouched (xs : List T) (dist : Distinct xs) (P : List T) :
    xs.length ≤ (xs.filter (fun i => decide (i∉P))).length+P.length := by
  let f := fun i => decide (i∉P)
  have choices := filt_count xs f
  have less := subset_len (xs.filter (fun i => !(f i))) P
    (filt_distinct _ dist) (by
      intro i hi
      have yes := (filt_mem hi).2
      simpa [f] using yes)
  change xs.length ≤ (xs.filter f).length + P.length
  omega

theorem far_cost (xs : List T) (g : T → Nat) (price : Nat) (near : T → Bool)
    (high : ∀ i, near i=false → price ≤ g i) :
    ((xs.filter (fun i => !(near i))).length:Int)*(price:Int) ≤
          (total (xs.map g):Int) := by
  induction xs with
  | nil => simp [total]
  | cons i xs ih =>
    rw [List.map_cons,total]
    cases e : near i
    · have paid := high _ e
      simp only [List.filter,e,Bool.not_false,↓reduceIte,List.length_cons,Int.ofNat_succ,
         Int.add_mul,Int.one_mul]
      omega
    · simp [List.filter,e]; omega

theorem spare_axis {all : List T} {x y : Box T} {k : Int} {m : Nat}
    (left : Proper m x.1 x.2) (dist : Distinct all) (size : all.length+1=m*m)
    (scale : 1≤b ∧ 65536*(b:Int)≤m)
    (long : ∀ i, (m:Int) ≤ 32*(budgetH x y i:Int))
    (P : List T) (short : P.length≤b) (axis : Bool) :
      200*(m:Int)*(b:Int) ≤ (total ((all.filter (fun i => decide (i∉P))).map
       (if axis then budgetV m k b x y else budgetH x y)):Int) := by
  let rest := all.filter (fun i => decide (i∉P))
  let near := fun i => decide (k-200*(b:Int)≤(x.1 i).1 ∧ (x.1 i).1≤k+200*(b:Int))
  have limit := bound_rect (o:=(k-200*(b:Int),1)) (height:=400*(b:Int)+1) (width:=m)
    (by omega) (by omega) left rest (filt_distinct _ dist) near (by
      intro i hi
      have dim := left.labeled i
      unfold InBoard at dim
      simp only [near,decide_eq_true_eq] at hi; dsimp [rectangle]; omega)
  have untouched' : all.length ≤ rest.length+P.length := untouched _ dist P
  have balance := filt_count rest near
  have small := Int.mul_le_mul_of_nonneg_right
    (show 400*(b:Int)+1+3≤(m:Int) by omega) (show 0≤(m:Int) by omega)
  rw [Int.add_mul] at small
  have enough : (m:Int) ≤ ((rest.filter (fun i => !(near i))).length:Int) := by omega
  have bound := far_cost rest (if axis then budgetV m k b x y else budgetH x y)
    (200*b) near (by
      intro i far
      have hi := long i
      simp [near] at far
      cases axis
      · simp; omega
      · simp only [↓reduceIte,budgetV,sideV]; omega)
  have result := Int.le_trans (Int.mul_le_mul_of_nonneg_right enough
      (show (0:Int)≤((200*b:Nat):Int) by omega)) bound
  rw [Int.ofNat_mul,←Int.mul_assoc,Int.mul_comm (m:Int) ((200:Nat):Int)] at result
  exact result

#print axioms spare_axis
end Parking
