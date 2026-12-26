-- SPDX-License-Identifier: MIT
-- 给棋盘二染色，区域内翻色。现在同色恰为过界一步，按零费用计算。
-- 两步牌若终点的四邻都在区域内，任意路线的非过界步数至少为二。
import PayerCutValue
open ClearRows
namespace Geo.Cut

def tint (Z : Mask) (u : XY) := (u.1+u.2+(if Z u then 1 else 0))%2
def Inner (Z : Mask) (u : XY) := ∀ v,Adj u v → Z v=Z u
def countOne (Z : Mask) (z v : XY) : Nat := if tint Z v=tint Z z then 0 else 1
def countTwo (Z : Mask) (z v : XY) : Nat :=
  if v=z then 0 else if tint Z v=tint Z z then 2 else 1

variable {Z : Mask} {u v w z : XY}

theorem backwards (e : Adj u v) : Adj v u := by unfold Adj at *;omega

theorem tint_flip (e : Adj u v) (same : Z u=Z v) : tint Z u≠tint Z v := by
  unfold tint
  rw [same]
  unfold Adj at e
  omega

theorem tint_same (e : Adj u v) (diff : Z u≠Z v) : tint Z u=tint Z v := by
  unfold tint
  unfold Adj at e
  cases a : Z u <;> cases b : Z v <;> simp [a,b] at diff ⊢ <;> omega

theorem stable_one (Z : Mask) (z : XY) : Stable Z (countOne Z z) := by
  intro u v e
  by_cases h : Z u=Z v
  · unfold countOne
    rw [if_pos h]
    split <;> omega
  rw [if_neg h]
  simp [countOne,tint_same e h]

theorem stable_two (inside : Inner Z z) : Stable Z (countTwo Z z) := by
  intro u v e
  by_cases h : Z u=Z v
  · rw [if_pos h]
    unfold countTwo
    by_cases uz : u=z
    · subst u
      have off := tint_flip (backwards e) h.symm
      simp [off]
      split <;> omega
    rw [if_neg uz]
    repeat' first | omega | split
  have un : u≠z := fun eq => h (by subst u;exact (inside v e).symm)
  have vn : v≠z := fun eq => h (by subst v;exact inside u (backwards e))
  simp [countTwo,un,vn,tint_same e h,h]

theorem works_nil (Z : Mask) (u : XY) : Works Z u u := by
  refine ⟨fun _ => 0,fun _ => Nat.zero_le _,?_⟩
  simp [md]

theorem works_one (e : Adj u v) (same : Z u=Z v) : Works Z u v := by
  refine ⟨_,stable_one Z u,?_⟩
  have off := tint_flip (backwards e) same.symm
  simp [countOne,off,md]
  unfold Adj at e
  omega

theorem works_two (uv : Adj u v) (vw : Adj v w) (diff : u≠w)
    (first : Z u=Z v) (last : Z v=Z w) (inside : Inner Z u) : Works Z u w := by
  refine ⟨_,stable_two inside,?_⟩
  have eq : tint Z w=tint Z u := by
    unfold tint
    rw [←last,←first]
    unfold Adj at *
    omega
  simp [countTwo,eq,Ne.symm diff,md]
  unfold Adj at *
  omega

#print axioms tint_flip
#print axioms stable_two
#print axioms works_two
end Geo.Cut
