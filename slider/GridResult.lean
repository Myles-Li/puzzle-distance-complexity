-- SPDX-License-Identifier: MIT
import GridKit

/-!
仅从素材表生成真实有限棋盘的完整静态证书，
并直接应用任意合法滑步下界。上游无需提供管中任一分量或门的结论。
-/
namespace Grid
open TileCharge Physical
namespace Raw
variable {r : Raw} {n : Nat} {β : Pos n} {qs : List (Pos n)}

theorem Ready.static (h : r.Ready n) (home : emb β = corner0) :
    RootStatic r.plan β (r.paint β) := by
  refine ⟨home,h.bias,h.total,h.distinct,h.print.no_start,?_,?_,h.stock.covered,
    h.unique,?_,?_,h.print.apart,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro p hp
    exact board_fixed (owner := r.owner) hp
  · intro m hm
    exact board_square β h.unique hm (h.fit _ hm)
  · intro y j hy
    obtain ⟨m,hm,_,eq⟩ := assign_member hy
    exact eq ▸ h.assigned _ hm
  · intro j hj
    obtain ⟨m,hm,eq⟩ := h.present j hj
    subst j
    exact ⟨m,hm,assign_here h.unique hm (by simp [Mark.labels]) r.owner⟩
  · exact fun _ _ _ => h.print.home
  · exact fun _ _ _ _ => h.print.split
  · exact fun _ _ => h.print.layout
  · exact h.stock.exact h.print h.doors (fun _ hm active => (h.off hm active).2)
  · rw [home]
    exact h.doors
  · exact fun _ hm active => (h.off hm active).2
  · exact fun _ hm active => (h.off hm active).1
  exact ⟨h.print.picture,h.directions,h.drawing.joint⟩

theorem cover (r : Raw) (x : Cell) (used : r.plan.tube x ≠ none) :
    ∃ m, m ∈ r.plan.marks ∧ x ∈ m.labels := by
  cases tx : r.plan.tube x with
  | none => contradiction
  | some j =>
    obtain ⟨m,hm,hx,_⟩ := assign_member tx
    exact ⟨m,hm,hx⟩

theorem Ready.lower (h : r.Ready n) (home : emb β = corner0)
    (walk : Walk β (r.paint β) β qs id β) (limit : qs.length ≤ r.plan.limit) :
    ∃ i vs, Junction.Tree r.g (r.plan.remaining i) vs ∧ vs.length = r.t ∧
      r.plan.cost i vs ≤ qs.length ∧
      (r.plan.cost i vs = qs.length → sideStep (!i) ∉ (β::qs).map emb) :=
  walk.root_lower (h.static home) limit

#print axioms Ready.static
#print axioms Ready.lower
end Raw
end Grid
