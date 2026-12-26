-- SPDX-License-Identifier: MIT
import GridOracle

/-!
有限随机串可以等权抽取一列确定性树。允许树、问题或输出重复。
对每一棵树，成功的目标数至多为提问次数加一。交换两重有限求和，
可得任意有理成功率下的自适应查询下界。
-/
namespace Grid.Valley
open PuzzleLogic SwitchCost
variable {V : Type} {m k : Nat}

def sum (f : V → Nat) : List V → Nat
  | [] => 0
  | x::xs => f x + sum f xs

theorem sum_add (f g : V → Nat) (xs : List V) :
    sum (fun x => f x + g x) xs = sum f xs + sum g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [sum,sum,sum,ih]; omega

theorem hit_sum (f : V → Bool) (xs : List V) :
    sum (fun x => (f x).toNat) xs = hits f xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [sum,hits,ih]

theorem rate (a b : Nat) (f : V → Nat) (xs : List V) (lb : ∀ x, a ≤ b*f x) :
    a*xs.length ≤ b*sum f xs := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih =>
    rw [sum,List.length_cons,Nat.mul_succ,Nat.mul_add]
    have := lb x
    omega

namespace Strategy

def countWins (K : Nat) (ds : List (Strategy m k)) (t : Bits m) :=
  hits (fun d => d.wins K t) ds

theorem single (K : Nat) (d : Strategy m k) :
    hits (d.wins K) (words m) ≤ k+1 := by
  rw [←hits_filter]
  obtain ⟨size,yes⟩ := trace K d
  exact Nat.le_trans (((words_list m).1.keep _).shorter
    (fun t mem => yes t (List.mem_filter.mp mem).2)) size

theorem total (K : Nat) (ds : List (Strategy m k)) :
    sum (countWins K ds) (words m) ≤ (k+1)*ds.length := by
  induction ds with
  | nil =>
    have no (xs : List (Bits m)) : sum (countWins K ([] : List (Strategy m k))) xs = 0 := by
      induction xs with
      | nil => rfl
      | cons x xs ih => rw [sum,ih];rfl
    rw [no]
    exact Nat.zero_le _
  | cons d ds ih =>
    have split : countWins K (d::ds) = fun t => (d.wins K t).toNat + countWins K ds t :=
      funext (fun _ => rfl)
    rw [split,sum_add,hit_sum,List.length_cons,Nat.mul_succ]
    rw [Nat.add_comm _ (k+1)]
    exact Nat.add_le_add (single K d) ih

theorem randomized (K : Nat) (ds : List (Strategy m k)) (pos : 0 < ds.length)
    (a b : Nat) (success : ∀ t, a*ds.length ≤ b*countWins K ds t) :
    a*2^m ≤ b*(k+1) := by
  have cmp := Nat.le_trans (rate _ _ _ (words m) success)
    (Nat.mul_le_mul_left b (total K ds))
  rw [words_size,Nat.mul_assoc a,Nat.mul_comm ds.length,
    ←Nat.mul_assoc,←Nat.mul_assoc] at cmp
  exact Nat.le_of_not_lt (fun gt => Nat.not_lt.mpr cmp (Nat.mul_lt_mul_of_pos_right gt pos))

theorem two_thirds (K : Nat) (ds : List (Strategy m k)) (pos : 0 < ds.length)
    (success : ∀ t, 2*ds.length ≤ 3*countWins K ds t) :
    2*2^m ≤ 3*(k+1) := randomized _ _ pos 2 3 success

#print axioms single
#print axioms total
#print axioms randomized
#print axioms two_thirds
end Strategy
end Grid.Valley
