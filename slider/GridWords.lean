-- SPDX-License-Identifier: MIT
import GridLogic

/-!
不依赖电路表示的双端树字。枚举条件只用粗图、起始两管和被选交口。
同一族实体盘同时实现每一个位串，公共底价由零件数算得。
-/
namespace Grid
open TileCharge Physical SwitchCost PuzzleLogic Upper.Forge
variable {m n : Nat} {k : Kit} {w : Wires m} {z y : Bits m} {β : Pos n}
  {i : Bool} {vs : List Nat}

def Word (w : Wires m) (k : Kit) (i : Bool) (y : Bits m) :=
  ∃ vs, Junction.Tree k.g (k.plan.remaining i) vs ∧ w.Reads vs y

theorem read_tree (legible : Readable k (w.tags z)) (tree : Junction.Tree k.g
    (k.plan.remaining i) vs) : w.Reads vs (fun j => decide (w.right j ∈ vs)) := by
  intro j
  have pair : w.left j ∈ vs ↔ w.right j ∉ vs :=
    legible _ _ (w.tags_pipe z j) _ _ tree
  simp [pair]

namespace Family
variable (a : Family w k n)

theorem tree_back (z : Bits m)
    (tree : Junction.Tree (a.root z).g ((a.root z).remaining i) vs) :
    Junction.Tree k.g (k.plan.remaining i) vs := by
  change Junction.Tree (a.kit z).g ((a.kit z).plan.remaining i) vs at tree
  rw [a.graph,a.remaining] at tree
  exact tree

theorem budget (width : m ≤ k.M) (z : Bits m) :
    a.K + 2*m ≤ (a.root z).limit := by
  have bound : m ≤ (a.root z).M := width
  rw [← a.cost z]
  exact limit_cost bound

theorem exact_price (bias : k.bias = 0) (z : Bits m) (i : Bool) (code : w.Reads vs y) :
    (a.root z).cost i vs = a.K + 2*distance z y := by
  rw [RootPlan.cost,a.hamming z code,← a.cost z,RootPlan.tip]
  have c : (a.root z).bias = 0 := bias
  unfold startCost
  rw [c]
  cases i <;> simp <;> omega

end Family

namespace Family
variable (a : Family w k n)

theorem make_word (names : Named k) (read : Readable k (w.tags a.seed))
    (home : emb β = corner0) (bias : k.bias = 0) (z : Bits m) (code : Word w k i y) :
    ∃ qs, Walk β (a.input β z) β qs id β ∧ qs.length = a.K + 2*distance z y ∧
      BothEnds β qs i := by
  obtain ⟨vs,tree,selected⟩ := code
  obtain ⟨qs,ok,fee,ends⟩ :=
    a.solve names (Readable.alternating a.slots read) home z tree
  exact ⟨qs,ok,fee.trans (a.exact_price bias z i selected),ends⟩

theorem read_word (read : Readable k (w.tags a.seed))
    (home : emb β = corner0) (bias : k.bias = 0) (width : m ≤ k.M) (z : Bits m)
    {qs : List (Pos n)} (ok : Walk β (a.input β z) β qs id β) (short : qs.length ≤ a.K + 2*m) :
    ∃ i y, Word w k i y ∧ a.K + 2*distance z y ≤ qs.length ∧
      (a.K + 2*distance z y = qs.length → BothEnds β qs i ∧
        sideStep (!i) ∉ (β::qs).map emb) := by
  obtain ⟨i,vs,selected,_,low,avoid⟩ :=
    ok.root_lower (a.static home z) (Nat.le_trans short (a.budget width z))
  have tree := a.tree_back z selected
  have written := read_tree read tree
  have eq := a.exact_price bias z i written
  refine ⟨i,_,⟨vs,tree,written⟩,eq ▸ low,?_⟩
  intro exactLen
  have side := avoid (eq.trans exactLen)
  have positive : 0 < qs.length := Nat.lt_of_lt_of_le ((a.root z).cost_pos i vs) low
  exact ⟨ok.both_ends home positive side,side⟩

#print axioms make_word
#print axioms read_word
end Family

end Grid
