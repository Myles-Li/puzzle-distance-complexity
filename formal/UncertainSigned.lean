-- SPDX-License-Identifier: MIT
-- 允许上移一格的有符号列读数。锁定时半径二。
import LoopBoard
namespace LoopLock
open Step

structure Signed (n t : Int) (rows cols : List Int) (x : Int → Int → Int) : Prop where
  positive : 1 ≤ t
  canonical : ∀ r, r ∈ rows → 0 ≤ r ∧ r < n
  bits : ∀ r, r ∈ rows → ∀ c, -1 ≤ x r c ∧ x r c ≤ 1
  support : ∀ r, r ∈ rows → ∀ c, avoid n c cols → x r c = 0
  sep : ∀ r s, r ∈ rows → s ∈ rows → r ≠ s → ∀ e : Int,
    -(2*t) ≤ e → e ≤ 2*t → (r+e)%n ≠ s%n

theorem signed_separates {n t : Int} {rows cols : List Int} {x : Int → Int → Int}
    (lay : Signed n t rows cols x) : separate n rows x := by
  intro r s hr hs hne c he
  have hrb := lay.bits r hr c
  have hsb := lay.bits s hs c
  have ht := lay.positive
  have e := add_congr he (x s c)
  rw [show r-x r c+x s c = r+(x s c-x r c) by omega, show s-x s c+x s c=s by omega] at e
  exact lay.sep r s hr hs hne _ (by omega) (by omega) e

end LoopLock

