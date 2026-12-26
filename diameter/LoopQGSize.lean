-- SPDX-License-Identifier: MIT
-- 控制尾对图规模的增量与原公式的重名情况无关。精确公式中的重名扣减前后抵消。
import LoopQGuard
import LoopQSize
namespace LoopLock.Quant.Guard
open Network Sparse
open SAT (Raw Clause Literal Three)
set_option maxHeartbeats 900000
variable {q r : Nat}
open SAT (names)

theorem cat_lost (a b : Raw) : lost (a++b)=lost a+lost b := by
  induction a with
  | nil => simp [lost]
  | cons c a ih => simp [lost,ih,Nat.add_assoc]

theorem cat_names (a b : Raw) :
    (names (a++b)).length=(names a).length+(names b).length := by
  induction a with
  | nil => simp [names]
  | cons c a ih => rw [List.cons_append,names_step,names_step a,ih,Nat.add_assoc]

theorem guard_names (q r k : Nat) :
    (names (guards q r k)).length=3*k+1 ∧ lost (guards q r k)=0 := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    have a : (test q r k).length=3 := rfl
    have b : loss (test q r k)=0 := by
      change (if guardBit q k=flag (k+1) then 1 else 0)=0
      rw [if_neg (by unfold guardBit flag; omega)]
    rw [guards,names_step,lost,ih.1,ih.2,a,b]
    omega

theorem orig_helper (q r k : Nat) (z : Int) : helper k≠orig q r z := by
  unfold helper orig
  split <;> try split
  all_goals omega

theorem body_left (q r k : Nat) (c : Clause) : loss (left q r k c)=0 := by
  cases c with
  | nil => rfl
  | cons p c =>
    change (if helper k=orig q r p.1 then 1 else 0)=0
    rw [if_neg (orig_helper _ _ _ _)]

theorem body_right (q r k : Nat) (c : Clause) : loss (right q r k c)=loss c := by
  cases c with
  | nil => rfl
  | cons p c =>
    cases c with
    | nil => rfl
    | cons t c =>
      cases c with
      | nil => rfl
      | cons u c =>
        cases c with
        | cons => rfl
        | nil =>
          change (if orig q r t.1=orig q r u.1 then 1 else 0)=(if t.1=u.1 then 1 else 0)
          by_cases h : t.1=u.1
          · simp [h]
          rw [if_neg (mt (orig_inj q r) h),if_neg h]

theorem body_names (q r k : Nat) (cs : Raw) :
    (names (body q r k cs)).length=3*cs.length+(names cs).length ∧
      lost (body q r k cs)=lost cs := by
  induction cs generalizing k with
  | nil => exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    have u : (left q r k c).length+(right q r k c).length=3+c.length := by
      cases c <;> simp [left,right] <;> omega
    rw [body,names_step,names_step,names_step cs,lost,lost,body_left,body_right,
        (ih (k+1)).1,(ih (k+1)).2,lost,List.length_cons]
    omega

theorem raw_size (cs : Raw) (q r : Nat) :
    (names (wrap cs q r)).length=3*cs.length+(names cs).length+6*r+1 ∧
      lost (wrap cs q r)=lost cs := by
  rw [wrap,cat_names,cat_lost,(guard_names _ _ _).1,(guard_names _ _ _).2,
      (body_names _ _ _ _).1,(body_names _ _ _ _).2]
  omega

theorem growth (q r : Nat) {cs : Raw} (h : Three cs) :
    (net (wrap cs q r) (width q r)).vs.length =
      (net cs q).vs.length + 108*cs.length+390*r+66 := by
  have a := exact_count (width q r) (three h q r)
  have b := exact_count q h
  rw [length,(raw_size cs q r).1,(raw_size cs q r).2] at a
  unfold width at *
  omega

theorem graph_bound (q r : Nat) {cs : Raw} (h : Three cs) :
    (net (wrap cs q r) (width q r)).vs.length≤216*cs.length+87*q+390*r+93 := by
  rw [growth q r h]
  have e := (sharp q h).2.2.1
  omega

theorem graph_match (cs : Raw) (q r : Nat) :
    (∀ y : Word (width q r),
      Hamiltonian (net (wrap cs q r) (width q r)).vs
        ((net (wrap cs q r) (width q r)).edges y)) ↔
    ∀ x : Word q, Accept cs x :=
  (uniform (wrap cs q r) (width q r)).trans (forall_iff cs q r)

end LoopLock.Quant.Guard
#print axioms LoopLock.Quant.Guard.raw_size
#print axioms LoopLock.Quant.Guard.growth
#print axioms LoopLock.Quant.Guard.graph_bound
#print axioms LoopLock.Quant.Guard.graph_match

