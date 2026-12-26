-- SPDX-License-Identifier: MIT
import GridDepth

/-!
在截断高度下，用有限最小值的实际表达式描述整个目标函数。
每个查询只有至多一个隐藏目标使回答偏离公共值，且恰少两步。
-/
namespace Grid.Dense
open PuzzleLogic SwitchCost
variable {m : Nat}

def nearest (w : Point m) := min (radius m) (distance w (code (decode w)))
def baseline (w : Point m) := min (radius m) (nearest w + 1)

theorem closest (w : Point m) :
    Parses (fun _ => True) (fun x => min (radius m) (distance w (code x))) (nearest w) := by
  refine ⟨⟨decode w,trivial,rfl⟩,?_⟩
  intro x _
  by_cases near : distance w (code x) < radius m
  · rw [nearest,decode_ok near]
    exact Nat.le_refl _
  dsimp only [nearest]
  omega

theorem envelope (t : Bits m) (w : Point m) :
    value t w = min (baseline w) (distance w (code t)) := by
  have less := via t t w
  rw [Valley.free] at less
  unfold baseline nearest
  by_cases hit : decode w=t
  · rw [value,hit,Valley.free]
    omega
  rw [value,Valley.paid hit] at less ⊢
  omega

theorem exception (t : Bits m) (w : Point m) :
    value t w + (if distance w (code t) < radius m then 1 else 0) = baseline w := by
  rw [envelope]
  unfold baseline nearest
  split
  · next near => rw [decode_ok near];omega
  omega

theorem disjoint {x y : Bits m} {w : Point m}
    (a : value x w ≠ baseline w) (b : value y w ≠ baseline w) : x=y := by
  have e := exception x w
  have f := exception y w
  apply distinct _ _ w <;> split at e <;> split at f <;> omega

theorem actual (pos : 0<m) (t : Bits m) (w : Point m) :
    let p := terrain m
    Exact p.rule (select p t w)
      (p.base+2*min (baseline w) (distance w (code t))) := by
  rw [← envelope]
  exact (landscape pos).exact _ _

#print axioms closest
#print axioms envelope
#print axioms exception
#print axioms disjoint
#print axioms actual
end Grid.Dense
