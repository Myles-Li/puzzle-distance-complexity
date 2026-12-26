-- SPDX-License-Identifier: MIT
-- 两个球覆盖整个置换集。一个连通分量若跨越两球，沿任一见证路径找出跨边。
import RectRadius
set_option maxHeartbeats 550000
set_option maxRecDepth 4096

namespace Rect
open P
variable {m n k : Nat} {p q : Board m n}

theorem Reachable.mul (a : Reachable p) (b : Reachable q) : Reachable (p*q) := by
  obtain ⟨i,u⟩ := a
  obtain ⟨j,v⟩ := b
  exact ⟨j+i,v.cat u⟩
theorem Reachable.rev (a : Reachable p) : Reachable p.rev := by
  obtain ⟨i,u⟩ := a
  exact ⟨i,u.rev⟩

-- 这一条只用到了覆盖、每步长一及逆步存在，不依赖奇偶分类定理。
theorem balls_connected (b : Board m n) (L : Nat)
    (cover : ∀ q, Short L q ∨ Short L (q*b))
    (reach : Reachable p) : Short (L+(1+L+L)) p := by
  by_cases near : Short (1+L+L) b
  · rcases cover p with good | good
    · exact good.extend (Nat.le_add_right _ _)
    have out := good.mul near.rev
    rw [assoc,cancel_rev,mul_one] at out
    exact out
  suffices h : Short L p from h.extend (Nat.le_add_right _ _)
  obtain ⟨l,h⟩ := reach
  induction h with
  | nil => exact Short.empty _
  | @snoc _ p q _ e ih =>
    rcases cover (q*p) with y|y
    · exact y
    have w := ((Short.unit e).mul ih).rev.mul y
    rw [rev_cancel_assoc] at w
    exact False.elim (near w)

-- 所有可达盘，不预设任意偶置换可达，也不要求知道给定词的长度。
theorem upper (hm : 2 ≤ m) (hn : 2 ≤ n) (h : Reachable p) :
    Short (1168*(m*n)) p := by
  have w := balls_connected _ _ (two_balls hm hn) h
  have h0 : 2*2≤m*n := Nat.mul_le_mul hm hn
  exact w.extend (by omega)

-- 任意偶个真正的换位之积。这里换位不是棋步；给出两两修补的实际可达性。
inductive Even : Board m n → Prop where
  | nil : Even 1
  | add {a b c d : Grid m n} {p : Board m n} (ab : a≠b) (cd : c≠d)
      (hp : Even p) : Even (sw a b*sw c d*p)

theorem even_reach (hm : 2 ≤ m) (hn : 2 ≤ n) (h : Even p) : Reachable p := by
  induction h with
  | nil => exact ⟨0,.nil⟩
  | add ab cd _ ih => exact (two_sw hm hn ab cd).reach.mul ih

theorem even_upper (hm : 2 ≤ m) (hn : 2 ≤ n) (h : Even p) :
    Short (1168*(m*n)) p := upper hm hn (even_reach hm hn h)

-- 两个互通的显式盘以同一方式计费，给出的词净作用把第一个送往第二个。
theorem between (hm : 2 ≤ m) (hn : 2 ≤ n) (h : Reachable (q*p.rev)) :
    ∃ k r, k ≤ 1168*(m*n) ∧ Steps k r ∧ r*p=q := by
  obtain ⟨l,hl,w⟩ := upper hm hn h
  exact ⟨l,q*p.rev,hl,w,by rw [assoc,rev_cancel,mul_one]⟩

end Rect
#print axioms Rect.balls_connected
#print axioms Rect.upper
#print axioms Rect.even_upper
#print axioms Rect.between
