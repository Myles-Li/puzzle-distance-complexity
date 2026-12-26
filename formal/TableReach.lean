-- SPDX-License-Identifier: MIT
-- 公用两种约定，分别量化所有置换补全和所有能由目标到达的补全。
import TableRare
import LoopQGSize

namespace LoopLock.Quant
open Tables Choice Family.Net
variable {cs : SAT.Raw} {q : Nat} {A B : Board}

def allSolvable (n : Int) (U V : Board) :=
  ∀ T, Both n U V T → Odd.Possible n T

def WorstFinite (n : Int) (U V : Board) (k : Int) :=
  ∀ T, Both n U V T → Odd.Possible n T → Within n T k

theorem equivalence {n k : Int} {U V : Board} (ok : allSolvable n U V) :
    WorstFinite n U V k ↔ Worst n U V k :=
  ⟨fun f _ t => f _ t (ok _ t),fun f _ t _ => f _ t⟩

theorem full (q : Nat) (h : SAT.Three cs) :
    allSolvable (sideN cs q) (table cs q (Choice.off _)) (table cs q (Choice.on _)) :=
  fun _ m => possible h m

theorem decision (q : Nat) (h : SAT.Three cs) :
    WorstFinite (sideN cs q) (table cs q (Choice.off _)) (table cs q (Choice.on _)) (budgetK cs q)
       ↔ ∀ x : Fin q → Bool, Accept cs x :=
  (equivalence (full q h)).trans (universal q h)

-- 用精确点数把隐常数展开。每个选择点少用七条标记行。
theorem edge_size (cs : SAT.Raw) (q : Nat) :
    sideN cs q+42*(q:Int)=48*((net cs q).vs.length:Int)+1 := by
  have t := size_base cs q
  have e : (net cs q).pins.length=q := by rw [pins,List.length_map]; exact ids_len q
  rw [sideN,wideSide,H,blocks,e]
  omega

theorem side_estimate (q : Nat) (h : SAT.Three cs) :
    2160*(cs.length:Int)+4134*(q:Int)+1297≤sideN cs q ∧
    sideN cs q≤5184*(cs.length:Int)+4134*(q:Int)+1297 := by
  have v := sharp q h
  have e := edge_size cs q
  omega

namespace Middle
variable {d : Nat}

theorem finite (h : SAT.Three cs) (q : Nat) (hd : 1≤d) :
    allSolvable (size cs q d) (view cs q d false) (view cs q d true) ∧
    (WorstFinite (size cs q d) (view cs q d false) (view cs q d true) (cap cs q d) ↔
       ∀ x : Guard.Word q, Accept cs x) :=
  ⟨full _ (three h q d),
    (equivalence (full _ (three h q d))).trans (decision h q hd)⟩

theorem side_estimate (q d : Nat) (h : SAT.Three cs) :
    size cs q d ≤ 10368*(cs.length:Int)+24870*(dim q d:Int)+6481 := by
  have w := (Quant.side_estimate (dim q d) (three h q d)).2
  rw [length] at w
  unfold size
  omega

end Middle
#print axioms decision
#print axioms side_estimate
#print axioms Middle.finite
#print axioms Middle.side_estimate
end LoopLock.Quant

