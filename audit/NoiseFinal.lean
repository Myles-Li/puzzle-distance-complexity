-- SPDX-License-Identifier: MIT
-- 对每个语言给出一张共同的表。位串布局只依赖长度，与语言及输入内容均无关。
import NoisePins
set_option maxHeartbeats 1200000
namespace CubicNoise
variable {m : Nat} {x y : Stream}

theorem prefix_eq (h : ∀ i, i<m → x i=y i) : word m x=word m y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [word,word,h m (by omega),ih (fun i hi => h i (by omega))]

theorem covers (w : List Bool) : ∃ x, word w.length x=w := by
  induction w with
  | nil => exact ⟨fun _ => false,rfl⟩
  | cons b w ih =>
    obtain ⟨x,e⟩ := ih
    let y := fun i => if i=w.length then b else x i
    have h : word w.length y=word w.length x :=
      prefix_eq (fun i hi => if_neg (by omega))
    refine ⟨y,?_⟩
    rw [List.length_cons,word,h,e]
    simp [y]

theorem linear (V : Language) :
    (∀ n, n^3≤table V n ∧ table V n≤n^3+n^2) ∧
    (∀ i j, i<j → table V i<table V j) ∧
    (∀ w, ∃ x, word w.length x=w) ∧
    ∀ m, Proper m (sidePins m) ∧ Proper m (budgetPins m) ∧
      (sidePins m).length+(budgetPins m).length+1=16*m+19 ∧
      ∀ x, 2≤value x (sidePins m) ∧
        (table V (value x (sidePins m))≤value x (budgetPins m) ↔ V (word m x)=true) := by
  refine ⟨envelope V,strict V,covers,?_⟩
  intro m
  obtain ⟨ls,_,hs⟩ := first m (fun _ => false)
  obtain ⟨lk,_,hk⟩ := second m (fun _ => false)
  refine ⟨hs,hk,by omega,?_⟩
  intro x
  rw [(first m x).2.1,(second m x).2.1]
  refine ⟨?_,realizes V m x⟩
  unfold side
  have := large m
  omega

end CubicNoise
#print axioms CubicNoise.linear
