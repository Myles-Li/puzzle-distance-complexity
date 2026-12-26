-- SPDX-License-Identifier: MIT
-- 精确最大距离的存在唯一性与统一上下界。依赖链全部在本目录，以 Init 为底。
import RectLower
set_option maxHeartbeats 550000
namespace Rect
open P
variable {m n k d : Nat}

def Bounds (m n k : Nat) := ∀ p : Board m n, Reachable p → Short k p

-- 最坏盘给一条实际 d 步词，它的任何实际词均至少 d 步。
def Diameter (m n d : Nat) :=
  Bounds m n d ∧ ∃ p : Board m n, Steps d p ∧ ∀ k, Steps k p → d≤k

theorem exists_diameter (b : Bounds m n k) :
    ∃ d, Diameter m n d ∧ d≤k := by
  induction k with
  | zero => exact ⟨0,⟨b,1,.nil,fun _ _ => Nat.zero_le _⟩,Nat.le_refl _⟩
  | succ k ih =>
    by_cases smaller : Bounds m n k
    · obtain ⟨d,h,hd⟩ := ih smaller
      exact ⟨d,h,by omega⟩
    have ex : ∃ p : Board m n, Reachable p ∧ ¬Short k p := by
      apply Classical.byContradiction
      intro e; apply smaller; intro p r
      exact Classical.byContradiction (fun h => e ⟨p,r,h⟩)
    obtain ⟨p,r,h⟩ := ex
    obtain ⟨u,hu,w⟩ := b p r
    have low (t : Nat) (v : Steps t p) : k+1≤t := by
      by_cases e : t≤k
      · exact False.elim (h ⟨t,e,v⟩)
      omega
    have e : u=k+1 := Nat.le_antisymm hu (low u w)
    subst u
    exact ⟨k+1,⟨b,p,w,low⟩,Nat.le_refl _⟩

theorem Diameter.le (h : Diameter m n d) (b : Bounds m n k) : d≤k := by
  obtain ⟨p,w,lo⟩ := h.2
  obtain ⟨i,hi,v⟩ := b p ⟨d,w⟩
  exact Nat.le_trans (lo i v) hi
theorem unique_diameter (a : Diameter m n d) (b : Diameter m n k) : d=k :=
  Nat.le_antisymm (a.le b.1) (b.le a.1)

theorem diameter_span (hm : 2 ≤ m) (hn : 2 ≤ n) (d0 : Diameter m n d) :
    span m n≤d := by
  obtain ⟨k,hk,w⟩ := d0.1 (shifted hm hn) ⟨_,shifted_word hm hn⟩
  exact Nat.le_trans (shifted_min hm hn w) hk

theorem linear_diameter (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ∃ d, Diameter m n d ∧ (∀ k, Diameter m n k → k=d) ∧
          2*(m*n)≤3*d ∧ d≤1168*(m*n) := by
  have bound : Bounds m n (1168*(m*n)) := fun _ r => upper hm hn r
  obtain ⟨d,h,hd⟩ := exists_diameter bound
  have lo := Nat.mul_le_mul_left 3 (diameter_span hm hn h)
  exact ⟨d,h,fun _ b => unique_diameter b h,Nat.le_trans (span_bound hm hn) lo,hd⟩

-- 固定最短路起点为标准盘与任意互通盘对的最大距离相同。
def PairDiameter (m n d : Nat) :=
  (∀ p q : Board m n, Reachable (q*p.rev) → ∃ k r, k≤d ∧ Steps k r ∧ r*p=q) ∧
  ∃ p q : Board m n, Reachable (q*p.rev) ∧ ∀ k r, Steps k r → r*p=q → d≤k

theorem pair_diameter (h : Diameter m n d) : PairDiameter m n d := by
  constructor
  · intro p q r
    obtain ⟨k,hk,w⟩ := h.1 _ r
    exact ⟨k,q*p.rev,hk,w,by simp [assoc]⟩
  obtain ⟨q,w,hq⟩ := h.2
  refine ⟨1,q,⟨d,by simpa using w⟩,?_⟩
  intro k r v eq
  simp only [mul_one] at eq
  subst r
  exact hq k v

end Rect
#print axioms Rect.exists_diameter
#print axioms Rect.unique_diameter
#print axioms Rect.linear_diameter
#print axioms Rect.pair_diameter
