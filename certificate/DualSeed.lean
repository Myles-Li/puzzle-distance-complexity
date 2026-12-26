-- SPDX-License-Identifier: MIT
-- 双端根的实格接入。已启动的是主干 P 和所选孤端 Q_i。另一支须从远处接入。
import Bank
import RootDirection

namespace Upper.Network
open TileCharge Units Pipe Corner
open Physical (RootPlan corner0 sideStep emb BothEnds Pos Board Walk)

structure Dual where
  bank : Nat → Net
  chart : Nat → Router
  center : Mosaic
  main : List Hop
  arm : Bool → Mosaic
  wire : Bool → List Hop

namespace Dual

def initial (d : RootPlan) (i : Bool) := root d.depth (d.tip i) i
def material (a : Dual) (d : RootPlan) (i : Bool) := initial d i ++ collect a.bank d.ids

-- 直接保存实际管格与预先选定的有向圈。以下检查只针对静态接缝。
structure Heads (a : Dual) (d : RootPlan) (i : Bool) : Prop where
  mid : a.center.Wound a.main
  bend : a.center.Free (d.depth,d.depth) (if i then .west else .north)
  core : ∀ k, (a.arm k).Wound (a.wire k)
  face : (a.arm i).Free (endBlock (d.tip i)) .west
  foot : ∀ p, Big (endBlock (d.tip i)) p → (a.arm i).Occ p
  trunk : a.bank d.P = net a.main
  chosen : a.bank (d.Q i) = branch (d.tip i) i false (a.wire i)
  other : a.bank (d.Q (!i)) = branch (d.tip (!i)) (!i) true (a.wire (!i))
  domain : ∀ j, j ∉ d.ids → a.bank j = []

variable {a : Dual} {d : RootPlan} {i : Bool} {P : Cell → Prop} {vs : List Nat}

theorem id_main (d : RootPlan) : d.P ∈ d.ids := by simp [RootPlan.ids]
theorem id_arm (d : RootPlan) (i : Bool) : d.Q i ∈ d.ids := by
  cases i <;> simp [RootPlan.ids]

theorem old_id {j : Nat} (mem : j ∈ d.ids) (seen : j ∉ d.remaining i) :
    j = d.P ∨ j = d.Q i := by
  simp [RootPlan.ids] at mem
  cases i <;> simp [RootPlan.remaining] at seen
  · rcases mem with a | b | c | f
    · exact .inl a
    · exact .inr b
    · exact False.elim (seen.1 c)
    · exact False.elim (seen.2 f)
  · rcases mem with a | b | c | f
    · exact .inl a
    · exact False.elim (seen.1 b)
    · exact .inr c
    · exact False.elim (seen.2 f)

theorem heads_start (h : a.Heads d i) :
    Seed a.bank (d.remaining i) (a.material d i) corner0 := by
  intro P cl start
  rw [material,closed_cat] at cl
  obtain ⟨all,use,link⟩ := fork_start (sizes d i) cl.1 start
  rw [trunk_cap] at link
  have main := collect_cl cl.2 _ (id_main d)
  have arm := collect_cl cl.2 _ (id_arm d i)
  rw [h.trunk] at main
  rw [h.chosen] at arm
  have active := h.mid.enter h.bend main link
  have front := head_start (h.core i) h.foot h.face arm use
  refine ⟨?_,fun lit => all_cat.mpr ⟨all,collect_all lit _⟩⟩
  intro j old
  by_cases mem : j ∈ d.ids
  · rcases old_id mem old with rfl | rfl
    · rwa [h.trunk]
    · rwa [h.chosen]
  · rw [h.domain _ mem]
    exact all_nil _

theorem initial_counts (d : RootPlan) (i : Bool) :
    total Unit.boxes (initial d i) = 0 ∧ total Unit.dots (initial d i) + 1 = d.tip i + d.depth := by
  obtain ⟨z,sz⟩ := fork_counts (sizes d i) i
  exact ⟨z,by unfold initial; omega⟩

theorem pipe_counts (h : a.Heads d i) :
    total Unit.dots (collect a.bank d.ids) =
      2 + total Unit.dots (collect a.bank d.rest) := by
  have front : total Unit.dots (a.bank (d.Q i)) = 0 := by
    rw [h.chosen]
    exact (branch_count (h.core i) _ _ _).2
  have back : total Unit.dots (a.bank (d.Q (!i))) = 2 := by
    rw [h.other]
    exact (branch_count (h.core (!i)) _ _ _).2
  rw [RootPlan.ids,collect,collect,collect,total_cat,total_cat,total_cat,h.trunk,h.mid.count.2]
  cases i <;> simp only [Bool.not_false,Bool.not_true] at front back <;> rw [front,back] <;> omega

theorem heads_only (h : ∀ j ∈ d.ids, ∀ p, Has (a.bank j) p → ¬ Adj corner0 p)
    {p : Cell} (mem : Has (a.material d i) p) (adj : Adj corner0 p) : p = sideStep i := by
  cases has_cat.mp mem with
  | inl x => exact first_only (sizes d i) x adj
  | inr x =>
    obtain ⟨j,hj,g⟩ := collect_has.mp x
    exact False.elim (h j hj _ g adj)

#print axioms heads_start
#print axioms pipe_counts
#print axioms heads_only

end Dual
end Upper.Network
