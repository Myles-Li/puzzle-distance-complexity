-- SPDX-License-Identifier: MIT
-- 预排和收尾统一调用的局部置换接口。只规定选中位置上的输出，其余位置允许改变。
import sparse.SharedGrid
namespace SharedGrid
open SlideCore SharedLine

def Placement (C : Nat) : Prop :=
  ∀ {n k N : Nat} {f g : Nat → Cell} {b : Cell},
    13 ≤ k → k*k ≤ n → n < (k+1)*(k+1) →
    Homes n k N b f → Homes n k N b g → inside n b → Safe k b →
    ∀ A : Board, ∃ B, Run n A B b b
      (C*(total N (fun j => dist (f j) (g j)) + n*(n*n-N) + n*n*k)) ∧
      ∀ j, j < N → B (g j) = A (f j)

end SharedGrid

