/-
SPDX-License-Identifier: MIT
内区总定理。四行任意起点的最终位置和费用均与排列无关，
且费用恰好等于该数字块的曼哈顿距离。第一段单独可读回整个排列。
-/
import GeoFree
namespace Geo
set_option maxHeartbeats 1500000
variable {q : Nat}

theorem canonical (a : Int) (p p' : Perm q) (z : XY) :
    circuit a p z=circuit a p' z ∧ (circuit a p z).cost=md z (circuit a p z).pos := by
  obtain ⟨r,z⟩ := z
  by_cases A : r=a
  · subst r
    by_cases h : marked q (132*(q:Int)) z
    · obtain ⟨i,e,be,rfl⟩ := h
      rw [markedA a p i be,markedA a p' i be]
      simp only [md,slot,true_and]
      omega
    · rw [freeA a p h,freeA a p' h]
      simp [md]
  by_cases B : r=a+1
  · subst r
    by_cases h : marked q (144*(q:Int)+1) z
    · obtain ⟨i,e,be,rfl⟩ := h
      rw [markedB a p i be,markedB a p' i be]
      simp only [md,slot,true_and]
      omega
    · rw [freeB a p h,freeB a p' h]
      simp only [md,true_and]
      omega
  by_cases C : r=a+2
  · subst r
    by_cases h : marked q (140*(q:Int)) z
    · obtain ⟨i,e,be,rfl⟩ := h
      rw [markedC a p i be,markedC a p' i be]
      simp only [md,slot,true_and]
      omega
    · rw [freeC a p h,freeC a p' h]
      simp only [md,true_and]
      omega
  by_cases D : r=a+3
  · subst r
    by_cases h : marked q (144*(q:Int)+1) z
    · obtain ⟨i,e,be,rfl⟩ := h
      rw [markedD a p i be,markedD a p' i be]
      simp only [md,slot,true_and]
      omega
    · rw [freeD a p h,freeD a p' h]
      simp only [md,true_and]
      omega
  rw [outer a p z A B C D,outer a p' z A B C D]
  simp [md]

theorem circuit_eq (a : Int) (p p' : Perm q) (z : XY) :
    compose (stageOne a p) (stageTwo a p) z =
      compose (stageOne a p') (stageTwo a p') z := (canonical a p p' z).1

theorem circuit_md (a : Int) (p : Perm q) (z : XY) :
    (compose (stageOne a p) (stageTwo a p) z).cost =
      md z (compose (stageOne a p) (stageTwo a p) z).pos := (canonical a p p z).2

#print axioms circuit_eq
#print axioms circuit_md
#print axioms read_slot
end Geo
