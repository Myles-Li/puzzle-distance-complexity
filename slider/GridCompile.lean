-- SPDX-License-Identifier: MIT
import GridInventory

/-!
把各管材料自动编译为全盘标记。四个指定的 U、N 移到表首；
这种重排不会改变任何实格的管号或三循环。
-/
namespace Grid
open TileCharge Physical
variable {k : Kit} {n j : Nat} {m : Mark} {x : Cell}

theorem Kit.special_unique (k : Kit) : Unique (k.special.map Mark.lo) := by
  simp [Kit.special,Kit.heads,Upper.Corner.head,Upper.Corner.U,Upper.Corner.N,
    Upper.Corner.stamp_lo,Upper.Corner.loc,coord,Kit.tip,Unique]
  omega

theorem Kit.is_other (k : Kit) (i : Bool) (hm : m ∈ Upper.Corner.leaves (k.tip i) i) :
    m.lo ∉ k.special.map Mark.lo := by
  simp [Upper.Corner.leaves] at hm
  rcases hm with rfl | rfl | rfl | rfl <;> cases i <;>
    simp [Kit.special,Kit.heads,Upper.Corner.head,Upper.Corner.U,Upper.Corner.N,
      Upper.Corner.H,Upper.Corner.G,Upper.Corner.F,Upper.Corner.B,Upper.Corner.stamp_lo,
      Upper.Corner.loc,coord,Kit.tip] <;> omega

theorem Kit.q_mem (k : Kit) (i : Bool) : k.Q i ∈ k.ids := by cases i <;> simp [Kit.ids]

namespace Kit.Ready

theorem four (h : k.Ready n) (hm : m ∈ k.special) :
    ∃ i, Upper.Unit.box m ∈ k.bank (k.Q i) := by
  simp [Kit.special] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact ⟨false,(h.heads false).1⟩
  · exact ⟨false,(h.heads false).2⟩
  · exact ⟨true,(h.heads true).1⟩
  exact ⟨true,(h.heads true).2⟩

theorem earlier (h : k.Ready n) (hm : m ∈ k.special) : m ∈ k.all := by
  obtain ⟨i,hi⟩ := h.four hm
  exact (collect_spec _ _ _).mpr ⟨_,k.q_mem i,hi⟩

theorem marks (h : k.Ready n) (m : Mark) : m ∈ k.raw.marks ↔ m ∈ k.all := by
  change m ∈ k.special ++ without (k.special.map Mark.lo) k.all ↔ _
  rw [concat_member,without_spec]
  constructor
  · rintro (first | rest)
    · exact h.earlier first
    exact rest.1
  intro hm
  by_cases old : m.lo ∈ k.special.map Mark.lo
  · obtain ⟨t,ht,lo⟩ := List.mem_map.mp old
    have first := lookup_hit h.all_unique (h.earlier ht) (lower_left t)
    rw [lo] at first
    have other := lookup_hit h.all_unique hm (lower_left m)
    have eq := Option.some.inj (first.symm.trans other)
    exact .inl (eq ▸ ht)
  exact .inr ⟨hm,old⟩

theorem lists (h : k.Ready n) (m : Mark) :
    m ∈ k.raw.marks ↔ ∃ j, j ∈ k.ids ∧ Upper.Unit.box m ∈ k.bank j :=
  (h.marks m).trans (collect_spec _ _ _)

theorem fresh (h : k.Ready n) : Unique (coverList k.raw.marks) := by
  refine cover_sublist h.all_unique (fun _ => (h.marks _).mp) ?_
  change Unique ((k.special ++ without (k.special.map Mark.lo) k.all).map Mark.lo)
  rw [List.map_append]
  refine unique_append _ _ k.special_unique
    (without_unique _ (head_uniqueness h.all_unique)) ?_
  intro x hx hit
  obtain ⟨t,ht,eq⟩ := List.mem_map.mp hit
  subst x
  exact ((without_spec _ _ _).mp ht).2 hx

theorem leaf_body (h : k.Ready n) (i : Bool) (hm : m ∈ Upper.Corner.leaves (k.tip i) i) :
    m ∈ k.raw.body :=
  (without_spec _ _ _).mpr ⟨(collect_spec _ _ _).mpr ⟨_,k.q_mem i,h.leaves i _ hm⟩,k.is_other i hm⟩

theorem normal_body (h : k.Ready n) (hj : j ∈ k.rest) (hm : Upper.Unit.box m ∈ k.bank j) :
    m ∈ k.raw.body := by
  have hj' : j ∈ k.ids := by simp [Kit.ids,hj]
  have inside := (h.lists _).mpr ⟨j,hj',hm⟩
  rcases (concat_member m k.special k.raw.body).mp inside with first | body
  · obtain ⟨i,mem⟩ := h.four first
    have eq := (h.owns (k.q_mem i) mem).symm.trans (h.owns hj' hm)
    have trouble := eq.symm ▸ hj
    have dp : Junction.distinct (k.P::k.Q false::k.Q true::k.rest) := h.frame.distinct
    cases i with
    | false => exact False.elim (dp.2.1 (by simp [trouble]))
    | true => exact False.elim (dp.2.2.1 trouble)
  exact body

theorem compile (h : k.Ready n) : k.raw.Ready n := by
  refine ⟨h.frame.drawing,h.frame.bias,h.total,h.frame.distinct,h.frame.room,
    fun i _ => h.leaf_body i,h.fresh,?_,?_,?_,?_,?_⟩
  · intro m hm
    obtain ⟨j,hj,mem⟩ := (h.lists _).mp hm
    exact h.fit j hj m mem
  · intro m hm
    obtain ⟨j,hj,mem⟩ := (h.lists _).mp hm
    rw [h.owns hj mem]
    exact hj
  · intro j hj
    obtain ⟨m,mem⟩ := h.inhabited _ hj
    exact ⟨m,(h.lists _).mpr ⟨j,hj,mem⟩,h.owns hj mem⟩
  · intro m hm
    obtain ⟨j,hj,mem⟩ := (h.lists _).mp hm
    rw [h.owns hj mem]
    exact h.stamped _ hj _ mem
  intro j u active
  obtain ⟨ordinary,split,lo,mem⟩ := h.post j u active
  exact ⟨ordinary,split,lo,h.normal_body ordinary mem⟩

theorem static (h : k.Ready n) {β : Pos n} (home : emb β = corner0) :
    RootStatic k.plan β (k.raw.paint β) := h.compile.static home

theorem lower (h : k.Ready n) {β : Pos n} (home : emb β = corner0) {qs : List (Pos n)}
    (walk : Walk β (k.raw.paint β) β qs id β) (limit : qs.length ≤ k.plan.limit) :
    ∃ i vs, Junction.Tree k.g (k.plan.remaining i) vs ∧ vs.length = k.t ∧
      k.plan.cost i vs ≤ qs.length ∧
      (k.plan.cost i vs = qs.length → sideStep (!i) ∉ (β::qs).map emb) :=
  h.compile.lower home walk limit

#print axioms lists
#print axioms compile
#print axioms static
#print axioms lower
end Kit.Ready
end Grid
