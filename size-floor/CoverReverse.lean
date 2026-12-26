-- SPDX-License-Identifier: MIT
-- 从表项到输入的路径可以反向使用，所需步数不变。
import CoverDefs

namespace Coverage

-- Path.step 在开头加入一步。沿原路径归纳即可在末尾添一步。
private theorem stepAtEnd {X : Type} {e : X → X → Prop}
    {x y z : X} {k : Nat} (p : Path e x y k) (a : e y z) : Path e x z (k+1) := by
  induction p with
  | stop => exact .step a (.stop z)
  | step edge _ ih => exact .step edge (ih a)

theorem reversePath {X : Type} {e : X → X → Prop} {x y : X} {k : Nat}
    (symm : Sym e) (p : Path e x y k) : Path e y x k := by
  induction p with
  | stop => exact .stop _
  | step edge _ ih => exact stepAtEnd ih (symm _ _ edge)

-- 两个方向都保留同一个表项和同一个长度，空路径也适用。
theorem orient {X : Type} {ok : X → Prop} {e : X → X → Prop}
    {hubs : List X} {r : Nat} (symm : Sym e) :
    Covers ok e hubs r ↔ ∀ x, ok x → ∃ h, h ∈ hubs ∧ ∃ k, k ≤ r ∧ Path e x h k := by
  constructor
  · intro cov x hx
    obtain ⟨h, mem, k, le, path⟩ := cov x hx
    exact ⟨h, mem, k, le, reversePath symm path⟩
  · intro cov x hx
    obtain ⟨h, mem, k, le, path⟩ := cov x hx
    exact ⟨h, mem, k, le, reversePath symm path⟩

#print axioms reversePath
#print axioms orient
end Coverage
