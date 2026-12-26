-- SPDX-License-Identifier: MIT
-- 根外格、孤端入口、主干入口及首尾动作。两种方向共用同一组证明。
import MirrorNet

namespace Upper.Corner
open TileCharge Physical Units Strip

def Sizes (d e : Int) := 1 ≤ d ∧ d+2 < e

variable {d e : Int} {i : Bool} {P : Cell → Prop}

theorem stem_ok (i : Bool) : Straight (stem i) := by
  cases i <;> constructor
  all_goals first
    | (intro x y h; simp [stem,coord] at h; exact h)
    | (intro x; simp [stem,coord,Adj])

theorem spur_ok (d : Int) (i : Bool) : Straight (spur d i) := by
  cases i <;> constructor
  all_goals first
    | (intro x y h; simp [spur,coord] at h; exact h)
    | (intro x; simp [spur,coord,Adj])

theorem sizes (d : RootPlan) (i : Bool) :
    Sizes (d.depth : Int) (d.tip i : Int) := by
  simp only [RootPlan.depth,RootPlan.tip,RootPlan.scale,Sizes]
  omega

theorem fork_range (s : Sizes d e) (i : Bool) : 0 < fork d i ∧ fork d i < e := by
  unfold Sizes at s
  cases i <;> simp [fork] <;> omega

theorem trunk_cap (d : Int) (i : Bool) :
    trunkDoor d i = Pipe.Side.cap (d,d) (if i then .west else .north) := by
  cases i <;> rfl

theorem isolated_door (e : Int) (i : Bool) : (U e i).g = stem i e := by
  simp [U,stamp_gate,bit,loc,stem]

theorem fork_counts (s : Sizes d e) (i : Bool) :
    total Unit.boxes (root d e i) = 0 ∧ (total Unit.dots (root d e i) : Int) = e+d-1 := by
  unfold Sizes at s
  obtain ⟨m₁,n₁⟩ := count (stem i) (by omega : 0 < e)
  obtain ⟨m₂,n₂⟩ := count (spur d i) (by omega : 0 < d)
  rw [root,total,total,arms,total_cat,total_cat,m₁,m₂,Unit.boxes,Unit.dots]
  refine ⟨rfl,?_⟩
  rw [Int.ofNat_add,Int.ofNat_add,n₁,n₂]
  change 1 + (e-0-1 + (d-0-1)) = e+d-1
  omega

theorem fork_sites (s : Sizes d e) (i : Bool) (p : Cell) :
    Has (root d e i) p ↔ p = corner0 ∨
      (∃ x, 0 < x ∧ x < e ∧ p = stem i x) ∨ (∃ y, 0 < y ∧ y < d ∧ p = spur d i y) := by
  unfold Sizes at s
  rw [root,has_cons,arms,has_cat,has _ (by omega : 0 < e),has _ (by omega : 0 < d)]
  exact Iff.rfl

theorem fork_packed (s : Sizes d e) (i : Bool) : Packed (root d e i) := by
  unfold Sizes at s
  rw [root,Units.Packed,arms,pack_cat]
  refine ⟨?_,packed (stem_ok _) _ _,packed (spur_ok _ _) _ _,?_⟩
  · intro p hp h
    change p = corner0 at hp
    subst p
    rw [has_cat,has _ (by omega : 0 < e),has _ (by omega : 0 < d)] at h
    rcases h with ⟨x,lo,_,eq⟩ | ⟨y,lo,_,eq⟩ <;>
      cases i <;> simp [corner0,stem,spur,coord] at eq <;> omega
  · intro p h k
    obtain ⟨x,_,_,rfl⟩ := (has _ (by omega : 0 < e) _).mp h
    obtain ⟨y,lo,_,eq⟩ := (has _ (by omega : 0 < d) _).mp k
    cases i <;> simp [stem,spur,coord] at eq <;> omega

theorem fork_start (s : Sizes d e) (cl : Closed (root d e i) P) (home : P corner0) :
    All P (root d e i) ∧ Open P (U e i).g ∧ Open P (trunkDoor d i) := by
  rw [root,closed_cons,arms,closed_cat] at cl
  have range := fork_range s i
  unfold Sizes at s
  have zero : stem i 0 = corner0 := by cases i <;> rfl
  obtain ⟨main,end₁⟩ := go (stem_ok i) (by omega : 0 < e) cl.2.1 (by rwa [zero])
  have p : P (spur d i 0) :=
    main _ ((has _ (by omega : 0 < e) _).mpr ⟨fork d i,range.1,range.2,rfl⟩)
  obtain ⟨side,end₂⟩ := go (spur_ok d i) (by omega : 0 < d) cl.2.2 p
  rw [root,all_cons,arms,all_cat,isolated_door]
  exact ⟨⟨all_dot home,main,side⟩,end₁,end₂⟩

theorem first_only (s : Sizes d e) {p : Cell} (h : Has (root d e i) p)
    (adj : Adj corner0 p) : p = sideStep i := by
  have rg := fork_range s i
  rcases (fork_sites s i _).mp h with rfl | ⟨x,l,_,rfl⟩ | ⟨x,l,_,rfl⟩ <;>
    cases i <;> simp [corner0,stem,spur,coord,sideStep,Adj] at adj ⊢ <;> omega

theorem fork_static (s : Sizes d e) {p : Cell} (h : Has (root d e i) p) :
    (across i p = 0 ∧ 0 ≤ along i p ∧ along i p < e) ∨
    (along i p = fork d i ∧ 0 < across i p ∧ across i p < d) := by
  unfold Sizes at s
  rcases (fork_sites s i _).mp h with rfl | ⟨x,l,r,rfl⟩ | ⟨x,l,r,rfl⟩ <;>
    cases i <;> simp [corner0,stem,spur,coord,along,across] <;> omega

#print axioms fork_start
#print axioms fork_counts
#print axioms fork_packed
#print axioms first_only
end Upper.Corner
