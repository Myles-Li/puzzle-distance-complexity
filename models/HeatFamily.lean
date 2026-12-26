-- SPDX-License-Identifier: MIT
-- 每个编号的 s 进制低 r 位给出 r 个独立选择。第一行到第 ⌊n/2⌋ 行容纳所有候选。
import HeatMotion
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin.Heat
set_option maxHeartbeats 1400000
variable {n k s r L : Nat} {f g : Nat → Nat}

theorem selected (big : 5≤n) (room : r*s≤n/2*(n/2))
    (small : ∀ i, f i<s) (other : ∀ i, g i<s)
    (eq : board n s f r=board n s g r) (i : Nat) (a : i<r) : f i=g i := by
  have pos := fit_id room a (small i)
  obtain ⟨j,v⟩ := sample big pos (show 0≤1 by decide)
  change (rowGoal n).1 j=left n (i*s+f i) at v
  have h : paint n s f r ((rowGoal n).1 j)=paint n s g r ((rowGoal n).1 j) :=
    congrArg (fun x : Normal n => x.1 j) eq
  rw [v,read n small a (small i),read n other a (small i),if_pos rfl] at h
  by_cases e : f i=g i
  · exact e
  rw [if_neg e] at h
  exact (apart _ _ h.symm).elim

def X (n r s : Nat) (u : Fin (s^r)) : Normal n := board n s (Mark.choice s u.val) r

theorem injective (big : 5≤n) (room : r*s≤n/2*(n/2)) (pos : 0<s) :
    ∀ u v, X n r s u=X n r s v → u=v := by
  intro u v e
  exact Fin.ext (Mark.choice_inj pos u.isLt v.isLt
    (selected big room (Mark.choice_small pos _) (Mark.choice_small pos _) e))

def members (n r s : Nat) := (Belt.indices (s^r)).map (X n r s)

theorem listed (big : 5≤n) (room : r*s≤n/2*(n/2)) (pos : 0<s) (even : r%2=0) :
    Distinct (members n r s) ∧ (members n r s).length=s^r ∧
    ∀ x∈members n r s, Filled n x ∧ Bottom.ready x ∧ score n x=2*r ∧
      ∃ k, k≤2816*n*r ∧ Walk (RealEdge n) x k (rowGoal n) := by
  refine ⟨distinct_image (injective big room pos) (Belt.index_fresh _),?_,?_⟩
  · rw [members,List.length_map,Belt.index_size]
  intro x m
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp m
  have h := Mark.choice_small pos u.val
  have z := solve big room h even
  exact ⟨z.1,ready big room h (Nat.le_refl r),score_all big room h (Nat.le_refl r),z.2⟩

theorem family_short (large : 128≤L) (lower : 2^L≤n) :
    let r := groups n L
    let s := options n L
    ∃ l : List (Normal n), Distinct l ∧ l.length=s^r ∧ ∀ x∈l,
      Filled n x ∧ Bottom.ready x ∧ score n x=2*r ∧
      ∃ k, k≤2816*n*r ∧ Walk (RealEdge n) x k (rowGoal n) := by
  have h := bounds large lower
  exact ⟨_,listed h.big h.room h.base h.even⟩

theorem family (large : 128≤L) (lower : 2^L≤n) :
    let r := groups n L
    let s := options n L
    ∃ l : List (Normal n), Distinct l ∧ l.length=s^r ∧ ∀ x∈l,
      Filled n x ∧ Bottom.ready x ∧ score n x=2*r ∧
      ∃ k, Walk (RealEdge n) x k (rowGoal n) := by
  obtain ⟨l,c,d,h⟩ := family_short large lower
  refine ⟨l,c,d,?_⟩
  intro x m
  obtain ⟨a,b,s,k,_,p⟩ := h x m
  exact ⟨a,b,s,k,p⟩

#print axioms injective
#print axioms family_short
#print axioms family
end Geo.Basin.Heat
