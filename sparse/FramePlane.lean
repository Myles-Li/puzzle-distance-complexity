-- 同一组逻辑地址在不同阶段的实格映射。普通槽沿两轴稳定插线，纵线跳过横线。
import sparse.FrameAxis
namespace Rated
open SlideCore SharedGrid
variable {n N H V i j k b t u x y r c : Nat} {safe : Cell → Prop}

inductive Address where
  | ordinary (i j : Nat)
  | row (r t x : Nat)
  | col (c u y : Nat)
open Address

def Inside (k b : Nat) : Address → Prop
  | ordinary i j => i<k*(b-4) ∧ j<k*(b-4)
  | Address.row r t x => r<k ∧ t<4 ∧ x<k*b
  | col c u y => c<k ∧ u<4 ∧ y<k*(b-4)

structure Plane (k b : Nat) where
  h : Axis k b
  v : Axis k b

noncomputable def Plane.atCell (p : Plane k b) : Address → Cell
  | ordinary i j => (place p.h i,place p.v j)
  | Address.row r t x => (startRow p.h r t,x)
  | col c u y => (place p.h y,startRow p.v c u)

theorem Plane.in_box (p : Plane k b) {z : Address} (ok : Inside k b z) (bound : k*b≤n) :
    inside n (p.atCell z) := by
  cases z with
  | ordinary _ _ =>
    exact ⟨Nat.lt_of_lt_of_le (p.h.inside ok.1) bound,Nat.lt_of_lt_of_le (p.v.inside ok.2) bound⟩
  | row _ _ _ =>
    exact ⟨Nat.lt_of_lt_of_le (p.h.w_inside ok.1 ok.2.1) bound,Nat.lt_of_lt_of_le ok.2.2 bound⟩
  | col _ _ _ =>
    exact ⟨Nat.lt_of_lt_of_le (p.h.inside ok.2.2) bound,Nat.lt_of_lt_of_le (p.v.w_inside ok.1 ok.2.1) bound⟩

theorem Plane.one (p : Plane k b) {z w : Address} (a : Inside k b z) (d : Inside k b w)
    (e : p.atCell z=p.atCell w) : z=w := by
  cases z <;> cases w <;> simp only [atCell,Prod.mk.injEq] at e
  · rw [p.h.inject e.1,p.v.inject e.2]
  · exact False.elim (p.h.avoid _ _ d.2.1 e.1)
  · exact False.elim (p.v.avoid _ _ d.2.1 e.2)
  · exact False.elim (p.h.avoid _ _ a.2.1 e.1.symm)
  · obtain ⟨r,t⟩ := p.h.wire_unique a.2.1 d.2.1 e.1
    rw [r,t,e.2]
  · exact False.elim (p.h.avoid _ _ a.2.1 e.1.symm)
  · exact False.elim (p.v.avoid _ _ a.2.1 e.2.symm)
  · exact False.elim (p.h.avoid _ _ d.2.1 e.1)
  · obtain ⟨r,t⟩ := p.v.wire_unique a.2.1 d.2.1 e.2
    rw [r,t,p.h.inject e.1]

theorem stable (a f : Axis k b) (i : Nat) :
    (place a i-place f i)+(place f i-place a i) ≤ 4 := by
  have := a.drift f i
  have := f.drift a i
  omega

theorem shifted (a f : Axis k b) (r : Nat) (t4 : t<4) :
    (startRow a r t-startRow f r t)+(startRow f r t-startRow a r t) ≤ b := by
  have := a.away r t t4
  have := f.away r t t4
  unfold startRow block
  omega

theorem Plane.short (p q : Plane k b) (i j : Nat) :
    dist (p.atCell (ordinary i j)) (q.atCell (ordinary i j))≤8 := by
  have := stable p.h q.h i
  have := stable p.v q.v j
  simp only [atCell,dist];omega

theorem Plane.long (p q : Plane k b) {z : Address} (h : Inside k b z) :
    dist (p.atCell z) (q.atCell z)≤b+4 := by
  cases z with
  | ordinary i j =>
    have := p.short q i j
    have := p.h.size
    omega
  | row r t x =>
    have s := shifted p.h q.h r h.2.1
    simp only [atCell,dist];omega
  | col c u y =>
    have := stable p.h q.h y
    have := shifted p.v q.v c h.2.1
    simp only [atCell,dist];omega

structure Schema (k b N H V : Nat) where
  locate : Nat → Address
  bounds : ∀ i, i<supportSize N H V → Inside k b (locate i)
  unique : Freight.Sep (supportSize N H V) locate
  slots : ∀ i, i≤N → ∃ u v, locate i=ordinary u v

noncomputable def Schema.embed (q : Schema k b N H V) (p : Plane k b) (i : Nat) :=
  p.atCell (q.locate i)

theorem Schema.frame (q : Schema k b N H V) (p : Plane k b)
    (fit : k*b≤n) (guards : ∀ i, i<supportSize N H V → safe (q.embed p i)) :
    Frame n N H V safe (q.embed p) :=
  ⟨⟨fun _ h => p.in_box (q.bounds _ h) fit,
    fun _ _ i j e => q.unique _ _ i j (p.one (q.bounds _ i) (q.bounds _ j) e)⟩,guards⟩

theorem Schema.cost (q : Schema k b N H V) (p v : Plane k b) :
    ExactShift.cost (supportSize N H V) (q.embed p) (q.embed v) ≤ (N+1)*8+(H+V)*(b+4) := by
  apply frame_cost
  · intro j hj
    obtain ⟨x,y,eq⟩ := q.slots _ hj
    rw [embed,embed,eq]
    exact p.short v x y
  intro j _ hj
  exact p.long v (q.bounds _ (by unfold supportSize;omega))

#print axioms Plane.one
#print axioms Schema.cost
end Rated
