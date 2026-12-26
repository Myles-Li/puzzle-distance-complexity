-- SPDX-License-Identifier: MIT
import LaneOdd

/-!
把同一直线上的奇数格净交换视作一步。转置时交换第一、第二轴的角色。
-/
namespace SlideCore
namespace Lane

def Hop (n : Nat) (s t : Cell) (k : Nat) :=
  ∀ B, Run n B (swap s t B) s t k

def span (r h i : Nat) := r ≤ i ∧ i < r + h

structure Plane (n r c h w : Nat) where
  pt : Nat → Nat → Cell
  high : 5 ≤ h
  wide : 5 ≤ w
  ok : ∀ {i j}, span r h i → span c w j → inside n (pt i j)
  inj : ∀ {i j k l}, pt i j = pt k l → i = k ∧ j = l
  metric : ∀ i j k l, dist (pt i j) (pt k l) = (i-k)+(k-i)+(j-l)+(l-j)

variable {n r c h w k : Nat} {s t : Cell}

def Plane.transpose (f : Plane n r c h w) : Plane n c r w h where
  pt i j := f.pt j i
  high := f.wide
  wide := f.high
  ok a b := f.ok b a
  inj eq := (f.inj eq).symm
  metric i j i' j' := by rw [f.metric]; omega

def standard {o : Cell} (e : fits n o h w) : Plane n o.1 o.2 h w where
  pt i j := (i,j)
  high := e.1
  wide := e.2.1
  ok a b := ⟨Nat.lt_of_lt_of_le a.2 e.2.2.1,Nat.lt_of_lt_of_le b.2 e.2.2.2⟩
  inj eq := Prod.mk.inj eq
  metric _ _ _ _ := rfl

theorem Hop.back (h : Hop n s t k) : Hop n t s k := by
  intro B
  have rev := (h (swap s t B)).reverse
  rw [swap_twice,swap_comm s t] at rev
  exact rev

theorem Hop.weaken {l : Nat} (h : Hop n s t k) (e : k ≤ l) : Hop n s t l :=
  fun B => (h B).weaken e

theorem Plane.lane (f : Plane n r c h w) {i j m : Nat}
    (a : span r h i) (b : span c w j) (e : j+m < c+w) :
    ∃ y, Pair n m (fun k => f.pt i (j+k)) y := by
  have sel : ∃ v, span r h v ∧ (i+1 = v ∨ v+1 = i) := by
    have hg := f.high
    unfold span at *
    by_cases z : i+1 < r+h
    · exact ⟨i+1,by omega,Or.inl rfl⟩
    · exact ⟨i-1,by omega,Or.inr (by omega)⟩
  obtain ⟨v,sv,iv⟩ := sel
  have bound : ∀ k, k ≤ m → span c w (j+k) := by unfold span at *; intros; omega
  refine ⟨fun k => f.pt v (j+k),fun k hk => f.ok a (bound k hk),
    fun k hk => f.ok sv (bound k hk),?_,?_,?_,?_,?_,?_⟩
  · intro k l _ _ neq eq
    have := f.inj eq
    omega
  · intro k l _ _ neq eq
    have := f.inj eq
    omega
  · intro k l _ _ eq
    have := f.inj eq
    omega
  all_goals intro k _; rw [f.metric]; omega

theorem Plane.right (f : Plane n r c h w) {i j l : Nat}
    (a : span r h i) (b : span c w j) (d : span c w l)
    (jl : j ≤ l) (par : j%2 ≠ l%2) : Hop n (f.pt i j) (f.pt i l) (11*w) := by
  let k := (l-j)/2
  have eq : j + (2*k+1) = l := by dsimp [k]; omega
  obtain ⟨y,ok⟩ := f.lane (m:=2*k+1) a b (by rw [eq]; exact d.2)
  intro B
  have run := ok.odd B
  simp only [Nat.add_zero,eq] at run
  exact run.weaken (by unfold span at b d; omega)

theorem Plane.horizontal (f : Plane n r c h w) {i j l : Nat}
    (a : span r h i) (b : span c w j) (d : span c w l)
    (par : j%2 ≠ l%2) : Hop n (f.pt i j) (f.pt i l) (11*w) := by
  by_cases jl : j ≤ l
  · exact f.right a b d jl par
  · exact (f.right a d b (by omega) (Ne.symm par)).back

theorem Plane.vertical (f : Plane n r c h w) {i k j : Nat}
    (a : span c w j) (b : span r h i) (d : span r h k)
    (par : i%2 ≠ k%2) : Hop n (f.pt i j) (f.pt k j) (11*h) :=
  f.transpose.horizontal a b d par

#print axioms Plane.horizontal
end Lane
end SlideCore

