-- SPDX-License-Identifier: MIT
import GridGlobal
import GridSelect

/-!
整合上界所需的全局性质。由每条管各自的局部激活表、费用和粗格图，
自动完成全盘互斥、在界内、端口与盘面一致、首尾邻格的所有检查。
-/
namespace Grid
open TileCharge Physical Coarse Upper
open Upper.Units Upper.Network
variable {k : Kit} {i : Bool} {vs : List Nat} {a : Dual} {j l n v : Nat}
variable {β : Pos n} {x : Cell} {u : Post} {m : Mark}

theorem Kit.Ready.no_post (h : k.Ready n) (head : j = k.P ∨ j = k.Q false ∨ j = k.Q true) :
    k.post j = none := by
  cases p : k.post j with
  | none => rfl
  | some u =>
    have left := (h.post _ _ p).1
    have du : Junction.distinct (k.P::k.Q false::k.Q true::k.rest) := h.frame.distinct
    rcases head with rfl | rfl | rfl
    · exact False.elim (du.1 (by simp [left]))
    · exact False.elim (du.2.1 (by simp [left]))
    exact False.elim (du.2.2.1 left)

theorem Kit.Ready.no_signal (h : k.Ready n) (hj : j ∈ k.ids) (hm : Unit.box m ∈ k.bank j)
    (none : k.post j = Option.none) : k.plan.sw.active m = false := by
  have id : k.raw.owner m = j := h.owns hj hm
  have empty : k.raw.post j = Option.none := none
  change k.raw.switches.active m = false
  simp [Raw.switches,id,empty]

theorem Kit.Ready.no_head (h : k.Ready n) (i : Bool) :
    k.plan.sw.active (k.plan.head i).U = false ∧ k.plan.sw.active (k.plan.head i).N = false := by
  have quiet : k.post (k.Q i) = none := h.no_post (by cases i <;> simp)
  exact ⟨h.no_signal (k.q_mem i) (h.heads i).1 quiet,
    h.no_signal (k.q_mem i) (h.heads i).2 quiet⟩

namespace Assembly
theorem fixed_board (d : Assembly k i vs a) (h : k.Ready n) :
    Lists (a.material k.plan i) k.plan.marks := by
  intro m
  rw [Dual.material,mem_cat,collect_mem]
  have never : Unit.box m ∉ Dual.initial k.plan i := by
    intro hit
    have positive := box_total hit
    rw [(Dual.initial_counts k.plan i).1] at positive
    omega
  rw [or_iff_right never]
  change (∃ j, j ∈ k.ids ∧ Unit.box m ∈ a.bank j) ↔ m ∈ k.raw.marks
  rw [h.lists]
  constructor
  · rintro ⟨j,hj,mem⟩
    exact ⟨_,hj,(d.fixed _ hj _).mp mem⟩
  rintro ⟨j,hj,mem⟩
  exact ⟨_,hj,(d.fixed _ hj _).mpr mem⟩

theorem setup (d : Assembly k i vs a) (h : k.Ready n) (s : Forge.Spec k n)
    (tree : Junction.Tree k.g (k.plan.remaining i) vs) :
    Setup k.g a.chart k.plan.D a.bank (k.plan.remaining i) vs (a.material k.plan i) n := by
  have live := real_selected s tree
  have subset : Junction.within (k.plan.remaining i) k.ids := by
    intro j hj
    rcases List.mem_cons.mp hj with eq | tail
    · rw [eq]
      exact k.q_mem _
    exact List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr tail)))))
  have du : Junction.distinct (k.P::k.Q false::k.Q true::k.rest) := s.distinct
  have fresh : Junction.distinct (k.plan.remaining i) := by
    have diff : k.Q (!i) ∉ k.rest := by
      cases i
      · exact du.2.2.1
      exact fun e => du.2.1 (List.mem_cons.mpr (.inr e))
    exact ⟨diff,du.2.2.2⟩
  refine ⟨fresh,k.plan.positive,?_,?_,?_,?_,fun _ => d.all_on h s,d.packed h⟩
  · intro v hv
    refine ⟨d.openPort _ hv,?_,?_⟩
    · rw [d.charts _ (live _ hv)]
      exact s.drawing.list _ (live _ hv)
    rw [d.charts _ (live _ hv)]
    exact (s.drawing.free _ (live _ hv)).symm
  · intro v hv w hw ne p left right
    exact h.frame.zones (live v hv) (live w hw) ne
      ((assembly_zone d (live _ hv)).mp left) ((assembly_zone d (live _ hw)).mp right)
  · intro v hv x z
    exact ⟨zone_on s (live _ hv) ((assembly_zone d (live _ hv)).mp z),d.clear h (live _ hv) z⟩
  intro j hj u hu
  exact mem_cat.mpr (.inr (collect_mem.mpr ⟨_,subset _ hj,hu⟩))

end Assembly

namespace Assembly
theorem static (d : Assembly k i vs a) (h : k.Ready n) (s : Forge.Spec k n)
    (tree : Junction.Tree k.g (k.plan.remaining i) vs) : a.Static k.plan i vs n := by
  have live := real_selected s tree
  refine ⟨d.heads,d.setup h s tree,d.fixed_board h,
    fun v hv => s.drawing.free v (live _ hv),?_,h.no_head,d.fees,
    fun _ hj _ => d.no_tip h hj,?_⟩
  · intro j head m mem
    have hj : j ∈ k.ids := by
      change j = k.P ∨ j = k.Q false ∨ j = k.Q true at head
      rcases head with rfl | rfl | rfl <;> simp [Kit.ids]
    exact h.no_signal hj ((d.fixed _ hj _).mp mem) (h.no_post head)
  intro v hv x zone
  exact h.frame.no_approach (live v hv) ((assembly_zone d (live v hv)).mp zone)

theorem solve (d : Assembly k i vs a) (h : k.Ready n) (s : Forge.Spec k n)
    (home : emb β = corner0) (tree : Junction.Tree k.g (k.plan.remaining i) vs) :
    ∃ qs, Walk β (k.raw.paint β) β qs id β ∧ qs.length = k.plan.cost i vs ∧ BothEnds β qs i :=
  Dual.exact_route (h.static home) k.raw.cover tree (d.static h s tree)

end Assembly

-- 只要求对一棵树能给出各管、各口的局部构件；任意走法的下界来自另一条独立证明。
def Furnished (k : Kit) :=
  ∀ i vs, Junction.Tree k.g (k.plan.remaining i) vs → ∃ a, Assembly k i vs a

theorem Kit.Ready.upper (h : k.Ready n) (s : Forge.Spec k n)
    (home : emb β = corner0) (bank : Furnished k) : TreeUpper k.plan β (k.raw.paint β) := by
  intro i vs tree
  obtain ⟨a,actual⟩ := bank i vs tree
  obtain ⟨qs,walk,cost,_⟩ := actual.solve h s home tree
  exact ⟨qs,walk,Nat.le_of_eq cost⟩

theorem Kit.Ready.optimal_iff (h : k.Ready n) (s : Forge.Spec k n)
    (home : emb β = corner0) (bank : Furnished k)
    (size : flaggedCount k.plan.sw.active k.plan.body ≤ k.M)
    (any : ∃ i vs, Junction.Tree k.g (k.plan.remaining i) vs)
    {qs : List (Pos n)} (legal : Walk β (k.raw.paint β) β qs id β) :
    ShortestClosed β (k.raw.paint β) qs ↔
      ∃ i vs, Junction.Tree k.g (k.plan.remaining i) vs ∧ k.plan.cost i vs = qs.length ∧
        BothEnds β qs i ∧ sideStep (!i) ∉ (β::qs).map emb ∧
        ∀ l ws, Junction.Tree k.g (k.plan.remaining l) ws → k.plan.cost i vs ≤ k.plan.cost l ws := by
  constructor
  · intro best
    obtain ⟨i,vs,t,_,eq,ends,avoids,opt⟩ :=
      best.direction (h.static home) size (h.upper s home bank) any
    exact ⟨i,vs,t,eq,ends,avoids,opt⟩
  rintro ⟨i,vs,_,eq,_,_,opt⟩
  refine ⟨legal,?_⟩
  intro path alt
  by_cases bound : path.length ≤ k.plan.limit
  · obtain ⟨l,ws,t,_,cost,_⟩ := h.lower home alt bound
    rw [← eq]
    exact Nat.le_trans (opt _ _ t) cost
  have limit := (h.static home).within size i vs
  omega

#print axioms Assembly.fixed_board
#print axioms Assembly.static
#print axioms Assembly.solve
#print axioms Kit.Ready.upper
#print axioms Kit.Ready.optimal_iff

end Grid
