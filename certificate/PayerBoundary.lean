-- SPDX-License-Identifier: MIT
-- 同一候选最短解的两种验优程序采用跨界单牌表时都在根节点停下，展开日志为空。
import PayerSeparation
open Parking OptimalSearch OptimalSearch.Sliding Belt.Reversed
namespace Geo.Cut

def Stops (n : Nat) (S : Normal n) (D : Nat) (H : Normal n → Nat) :=
  ∀ next : Normal n → List (Normal n),
    (∀ m,AStar.check next H 1 D (rowGoal n) (m+1) (AStar.init S)=some (true,AStar.init S)) ∧
    ∀ prune,IDAStar.trial next H 1 S (rowGoal n) prune (D-1)=.failed (some D) []

theorem no_scan {n : Nat} {S : Normal n} {Z : Mask} {p : Number n}
    (ok : Sharp n Z p S) : Stops n S (score n S+2) (sum n Z p) := by
  intro next
  constructor
  · intro m
    rw [AStar.check]
    simp [AStar.init,AStar.pick,AStar.score,ok.1]
  intro prune
  rw [IDAStar.trial,IDAStar.visit]
  simp [IDAStar.key,IDAStar.root,ok.1]

theorem one_bit {n : Nat} (big : 512≤n) :
    ∃ (S : Normal n) (p : Number n),
      (rowGoal n).1 p=Comb.corner n 0 0 ∧
      Exact (RealEdge n) S (rowGoal n) (score n S+2) ∧
      Sharp n (wall n) p S ∧ Stops n S (score n S+2) (sum n (wall n) p) ∧
      ∀ b,35*b<n*n →
        Axis.jointAll n b b S=score n S ∧
        Forced n (multiplicity (n/256)) 1 (score n S+2) S (Axis.jointAll n b b) ∧
        ∀ L,0<L → Wind.Universal n b b L S := by
  have two : 2≤n/256 := by omega
  have fit : 256*(n/256)≤n := by omega
  obtain ⟨low,cmp⟩ := Comb.supply two fit
  obtain ⟨S,p,home,base,_,strong,main⟩ := Wind.separation big
  exact ⟨S,p,home,base.2.1,strong,no_scan strong,fun b small => main b b (by omega) (by omega)⟩

#print axioms no_scan
#print axioms one_bit
end Geo.Cut
