-- SPDX-License-Identifier: MIT
import MDBAnyBoard
import MDWeightedOrder
/-!
最终连到任意合法方盘的两类最短解数。额外输入的步长未经信任。
唯一外部长度条件是可解则存在一条不超过 L 的走法。
-/
namespace MDBudget.AnyBoard
open MDVisit MDJoin MDJoin.Arrow Belt.Reversed MDFlow.Bip Weighted
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

def attained (X : Normal n) (k : Nat) :=
  ∃ ds,Moves n X ds (rowGoal n) ∧ ds.length=k

def optimal (X : Normal n) (k : Nat) :=
  attained X k ∧ ∀ ds,Moves n X ds (rowGoal n) → k≤ds.length

def wins (X : Normal n) (x y : Cell) (k : Nat) :=
  optimal X k ∧ ∃ u v,
    Card (fun ds => Moves n X ds (rowGoal n) ∧ ds.length=k ∧ uses X x y ds=true) u ∧
    Card (fun ds => Moves n X ds (rowGoal n) ∧ ds.length=k ∧ uses X x y ds=false) v ∧
    v<u

def enough (X : Normal n) (L : Nat) :=
  ∀ ds,Moves n X ds (rowGoal n) → ∃ w,Moves n X w (rowGoal n) ∧ w.length≤L

variable {n : Nat} {a : Array Nat} {X : Normal n} (h : Belt.Solid n X) (p : Raster.Packed n X a)
  (x y : Cell)

theorem positive (k : Nat) :
    attained X k ↔ 0<(score n a x y k).1+(score n a x y k).2 := by
  have u := PriorityBoard.nonempty_iff (genuine h p x y k true)
  have v := PriorityBoard.nonempty_iff (genuine h p x y k false)
  simp only [pick,if_true,if_false,Bool.false_eq_true] at u v
  constructor
  · rintro ⟨ds,m,t⟩
    cases e : uses X x y ds with
    | true =>
      have c := u.mp ⟨ds,m,t,e⟩
      omega
    | false =>
      have c := v.mp ⟨ds,m,t,e⟩
      omega
  intro d
  by_cases z : 0<(score n a x y k).1
  · obtain ⟨ds,m,t,_⟩ := u.mpr z
    exact ⟨ds,m,t⟩
  obtain ⟨ds,m,t,_⟩ := v.mpr (by omega)
  exact ⟨ds,m,t⟩

theorem passage (k : Nat) :
    atIndex (score n a x y) k ↔ wins X x y k := by
  constructor
  · rintro ⟨prior,cmp⟩
    refine ⟨⟨(positive h p x y k).mpr (by omega),?_⟩,
      _,_,genuine h p x y k true,genuine h p x y k false,cmp⟩
    intro ds w
    have u := (positive h p x y ds.length).mp ⟨ds,w,rfl⟩
    by_cases lt : ds.length<k
    · have r := prior _ lt
      omega
    omega
  rintro ⟨⟨_,least⟩,u,v,c,d,m⟩
  rw [Card.unique c (genuine h p x y k true),Card.unique d (genuine h p x y k false)] at m
  refine ⟨?_,m⟩
  intro j less
  have z : ¬attained X j := by
    rintro ⟨ds,e,t⟩
    have := least ds e
    omega
  rw [positive h p x y] at z
  omega

theorem verify_length (L k : Nat) :
    side L<count L (focus k (padded L (test n a x y))) ↔ k≤L ∧ wins X x y k := by
  rw [tested]
  change (Digits.first ((indices (L+1)).map (score n a x y)) ∧
    seen ((indices (L+1)).map (score n a x y))=some k) ↔ _
  rw [marked,passage h p,Nat.lt_succ_iff]

theorem unrestricted (L : Nat) (bound : enough X L) :
    side L<count L (padded L (test n a x y)) ↔ ∃ k,wins X x y k := by
  rw [votes_ok]
  change Digits.first ((indices (L+1)).map (score n a x y)) ↔ _
  rw [earliest]
  constructor
  · rintro ⟨k,_,z⟩
    exact ⟨k,(passage h p _ _ _).mp z⟩
  rintro ⟨k,z⟩
  obtain ⟨ds,m,_⟩ := z.1.1
  obtain ⟨w,s,t⟩ := bound ds m
  have u := z.1.2 w s
  exact ⟨k,by omega,(passage h p _ _ _).mpr z⟩

#print axioms positive
#print axioms passage
#print axioms verify_length
#print axioms unrestricted
end MDBudget.AnyBoard
