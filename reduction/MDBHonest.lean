-- SPDX-License-Identifier: MIT
import MDBOracle
/-!
用实表枚举器给出一个具体计数函数，独立检查上一步的查询承诺可实现。
内部运行可以是指数级，单次查询的前后处理不会调用此枚举器。
-/
namespace MDBudget.Oracle
open MDJoin MDJoin.Arrow MDFlow.Bip MDFlow DirectedTRVB Belt.Reversed Parking OptimalSearch
set_option maxHeartbeats 1500000

def accepted (n : Nat) (a : Output.Sheet n) :=
  let k := (Rows.distance n a.1).val
  (strings k).filter (fun ds => (Rows.verifyAt n a k ds).val)

def honest : Ask := fun n a =>
  let k := (Rows.distance n a.1).val
  Binary.bits (2*k+1) (accepted n a).length

theorem filter_short {A : Type} (f : A → Bool) (l : List A) :
    (l.filter f).length≤l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.filter_cons,List.length_cons]
    split
    · exact Nat.succ_le_succ ih
    exact Nat.le.step ih

theorem capacity (n : Nat) (a : Output.Sheet n) :
    (accepted n a).length<2^(2*(Rows.distance n a.1).val+1) := by
  let k := (Rows.distance n a.1).val
  have h := filter_short (fun ds => (Rows.verifyAt n a k ds).val) (strings k)
  rw [strings_length] at h
  change _ < 2^(2*k+1)
  rw [Nat.pow_succ,Nat.pow_mul,show 2^2=4 from rfl]
  have a₀ : 0 < 4^k := Nat.pow_pos (by decide)
  exact Nat.lt_of_le_of_lt h (by omega)

theorem legal {n : Nat} {X : Normal n} (full : Belt.Solid n X) :
    Card (fun ds => Moves n X ds (rowGoal n) ∧ ds.length=Geo.score n X)
      (Binary.value (honest n (Output.entries n X))) := by
  let k := Geo.score n X
  let a := Output.entries n X
  rw [honest,Binary.bits_value _ _ (capacity _ _)]
  rw [accepted]
  dsimp only
  rw [(Rows.mass n X).1]
  refine ⟨_,apart_keep (strings_clean k) (fun ds => (Rows.verifyAt n a k ds).val),?_,rfl⟩
  intro ds
  rw [List.mem_filter,strings_iff,(Rows.verifyAt_ok full k ds).1]
  exact ⟨fun t => t.2,fun t => ⟨t.2,t⟩⟩

theorem answers_honest : Answers honest := by
  intro n X h _ _ _ _ d
  have e : (fun ds => Moves n X ds (rowGoal n) ∧ Exact (RealEdge n) X (rowGoal n) ds.length)=
      (fun ds => Moves n X ds (rowGoal n) ∧ ds.length=Geo.score n X) := by
    funext ds
    apply propext
    constructor
    · rintro ⟨v,k⟩
      exact ⟨v,Nat.le_antisymm (k.2 _ d.1) (d.2 _ k.1)⟩
    rintro ⟨v,k⟩
    exact ⟨v,k.symm ▸ d⟩
  rw [e]
  exact legal h

#print axioms answers_honest

end MDBudget.Oracle
