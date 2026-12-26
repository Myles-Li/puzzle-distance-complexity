-- SPDX-License-Identifier: MIT
-- 底半盘的首次上行支付，与每个反置对的首访支付互不重叠。
import HeatTax
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin.Heat
set_option maxHeartbeats 1100000
variable {n r s k L : Nat} {x y : Normal n} {f : Nat → Nat}

-- 从底部出发，到达任意分数不高于初盘的异盘之前，必须先跨过高势垒。
theorem wall (ok : Filled n x) (home : Bottom.ready x)
    (p : Walk (RealEdge n) x k y) (other : y≠x) (cheap : score n y≤score n x) :
    ∃ u i j, Walk (RealEdge n) x i u ∧ Walk (RealEdge n) u j y ∧ i+j=k ∧
      Bottom.Held x u ∧ n/2-1≤i ∧ score n x+(n/2-1)≤score n u := by
  rcases Bottom.split ok p with ⟨held,_⟩|⟨u,i,j,a,b,len,held,atTop⟩
  · have eq := Bottom.score_change home held
    exact (other (zero_move ok held.full.1 (by omega))).elim
  obtain ⟨_,_,cross,change⟩ := Bottom.crossing home held atTop
  have low : displacement n x u≤i :=
    md_le (clean_labels _) (complete_labels _) (reverse_path a)
  exact ⟨u,i,j,a,b,len,held,by omega,by omega⟩

theorem strict (big : 5≤n) (home : Bottom.ready x) (e : RealEdge n x y) :
    score n y=score n x+1 := by
  obtain ⟨i,h⟩ := e.2.2.2.2
  have a := e.2.2.1
  rw [home.1] at a
  apply breaks_tile e h
  apply home.2
  rw [h]
  simp only [Adj,rowGoal,Bottom.base] at a ⊢
  omega

theorem distance (big : 5≤n) (room : r*s≤n/2*(n/2))
    (small : ∀ i, f i<s) (pos : 0<r) (ok : Filled n (board n s f r))
    (p : Walk (RealEdge n) (board n s f r) k (rowGoal n)) :
    4*r+2*(n/2-1)≤k := by
  have value : score n (board n s f r)=2*r := score_all big room small (Nat.le_refl r)
  have not_done : rowGoal n≠board n s f r := by
    intro e
    rw [←e,zero_score] at value
    omega
  have cheap : score n (rowGoal n)≤score n (board n s f r) := by
    rw [zero_score]
    exact Nat.zero_le _
  obtain ⟨u,i,j,_,after,len,held,pre,climb⟩ :=
    wall ok (ready big room small (Nat.le_refl r)) p not_done cheap
  let g : Fin r → Nat := chosen s f
  have every (a : Fin r) : Mirror u (g a) :=
    untouched held big (fit_id room a.isLt (small a)) (start_pair big room small a.isLt)
  have debt : tax g u=r := all_pay (g:=g) every
  have due := finish_tax (g:=g) (unique_choice small) after
  omega

-- 可复用的加强结论。下界适用于任意解，上界由显式成对换位路径给出。
theorem family_bounds (large : 128≤L) (lower : 2^L≤n) :
    let r := groups n L
    let s := options n L
    ∃ l : List (Normal n), Distinct l ∧ l.length=s^r ∧ ∀ x∈l,
      Filled n x ∧ Bottom.ready x ∧ score n x=2*r ∧
      (∀ i, weight (rowGoal n) x i≤1) ∧
      (∀ y, RealEdge n x y → score n y=score n x+1) ∧
      (∀ k, Walk (RealEdge n) x k (rowGoal n) → 4*r+2*(n/2-1)≤k) ∧
      ∃ k, k≤2816*n*r ∧ Walk (RealEdge n) x k (rowGoal n) := by
  have b := bounds large lower
  have facts := listed b.big b.room b.base b.even
  refine ⟨_,facts.1,facts.2.1,?_⟩
  intro x m
  obtain ⟨ok,h,v,a⟩ := facts.2.2 x m
  refine ⟨ok,h,v,?_,fun _ e => strict b.big h e,?_,a⟩
  · obtain ⟨u,_,rfl⟩ := List.mem_map.mp m
    exact fun i => near n _ (Mark.choice_small b.base u.val) ((rowGoal n).1 i)
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp m
  exact fun _ p => distance b.big b.room (Mark.choice_small b.base u.val) b.positive ok p

#print axioms wall
#print axioms distance
#print axioms family_bounds
end Geo.Basin.Heat
