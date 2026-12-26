/-
SPDX-License-Identifier: MIT
不依赖目标盘、障碍行及几何构造的位移薄层计数定理。
开链先扣去空格净位移 d；余下每两个单位最多再出现一个闭环根。
-/
import BasinPack
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin
set_option maxHeartbeats 1200000
namespace Ink
variable {n m h d : Nat} {x y : Normal n}

theorem distinct_bound {m b : Nat} (f : Fin m → Nat)
    (small : ∀ i, f i<b) (inj : ∀ i j, f i=f j → i=j) : m≤b := by
  induction m generalizing b with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    let last : Fin (m+1) := ⟨m,Nat.lt_succ_self _⟩
    cases b with
    | zero => exact False.elim (Nat.not_lt_zero _ (small last))
    | succ b =>
      let g := fun i : Fin m => f ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩
      have top (i : Fin m) : g i≤b := Nat.le_of_lt_succ (small _)
      have ne (i : Fin m) : g i ≠ f last := by
        intro e
        have absurd := congrArg Fin.val (inj _ _ e)
        change i.val=m at absurd
        exact Nat.ne_of_lt i.isLt absurd
      let cut := fun i => if g i=b then f last else g i
      apply Nat.succ_le_succ
      apply ih cut
      · intro i
        have := top i
        have := ne i
        have := small last
        dsimp only [cut]
        split <;> omega
      intro i j e
      have ni := ne i
      have nj := ne j
      have same : g i=g j := by
        dsimp only [cut] at e
        split at e <;> split at e <;> omega
      exact Fin.ext (congrArg (@Fin.val (m+1)) (inj _ _ same))

structure Ticket (x y : Normal n) (d h k : Nat) : Prop where
  unpacked : ∃ rs w, Trace x y (moved x y) x.2 rs w ∧ Sorted n rs ∧
    rs.length≤(h-d)/2 ∧ w.length=h ∧ k=encode w+16^h*packed n ((h-d)/2) rs

theorem ticket (ox : Filled n x) (oy : Filled n y) (dist : displacement n x y=h)
    (blank : d≤md x.2 y.2) : ∃ k, Ticket x y d h k := by
  obtain ⟨rs,w,t⟩ := make_track ox oy (first_tip ox oy)
    (fresh_filter _ (clean_labels _)) (fun _ m => moved_iff.mp m)
  have len := t.cost.trans ((moved_mass _ _).trans dist)
  have pay := t.pay
  exact ⟨_,⟨rs,w,t.trace,t.order,by omega,len,rfl⟩⟩


theorem Ticket.small {k : Nat} (t : Ticket x y d h k) :
    k<16^h*ball (n*n) ((h-d)/2) := by
  obtain ⟨rs,w,_,order,size,len,rfl⟩ := t.unpacked
  have first := encode_bound w
  rw [len] at first
  have second := Nat.mul_le_mul_left (16^h) (Nat.succ_le_of_lt (packed_bound order size))
  rw [Nat.mul_succ] at second
  omega

theorem Ticket.inj {v : Normal n} {k : Nat}
    (ox : Filled n x) (oy : Filled n y) (ov : Filled n v)
    (t : Ticket x y d h k) (s : Ticket x v d h k) : y=v := by
  obtain ⟨rs,w,a,order,size,len,eq⟩ := t.unpacked
  obtain ⟨rt,u,b,sorted,room,long,eq'⟩ := s.unpacked
  have longW := encode_bound w
  have longU := encode_bound u
  rw [len] at longW
  rw [long] at longU
  have digits := eq.symm.trans eq'
  have tall : 0<16^h := Nat.pow_pos (by decide)
  have split := congrArg (fun m : Nat => m/(16^h)) digits
  dsimp only at split
  rw [Nat.add_mul_div_left _ _ tall,Nat.add_mul_div_left _ _ tall,
      Nat.div_eq_of_lt longW,Nat.div_eq_of_lt longU,Nat.zero_add,Nat.zero_add] at split
  have roots := packed_inj order sorted size room split
  subst rt
  have word := encode_inj (len.trans long.symm) (Nat.add_right_cancel digits)
  subst u
  exact a.unique ox oy ov b

end Ink

theorem slice_bound {n d h : Nat} {x : Normal n} {ys : List (Normal n)}
    (ok : Filled n x)
    (unique : ∀ a b : Fin ys.length, ys.get a=ys.get b → a=b)
    (cost : ∀ y, y∈ys → Filled n y ∧ displacement n x y=h ∧ d≤md x.2 y.2) :
    ys.length≤16^h*ball (n*n) ((h-d)/2) := by
  have good (i : Fin ys.length) := cost (ys.get i) (List.get_mem _ i.val i.isLt)
  have ex (i : Fin ys.length) := Ink.ticket ok (good i).1 (good i).2.1 (good i).2.2
  let f := fun i => Classical.choose (ex i)
  have hf (i) : Ink.Ticket x (ys.get i) d h (f i) := Classical.choose_spec (ex i)
  apply Ink.distinct_bound f (fun i => (hf i).small)
  intro i j same
  exact unique i j (Ink.Ticket.inj ok (good i).1 (good j).1 (hf i) (same.symm ▸ hf j))

#print axioms slice_bound
end Geo.Basin
