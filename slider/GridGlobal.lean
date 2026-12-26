-- SPDX-License-Identifier: MIT
import GridAssembly

/-!
把各管独立的材料与走法单格接到同一条选择树。
所有跨管互斥由粗格布局推出，不要求上游再次枚举全体实格对。
-/
namespace Grid
open TileCharge Physical Coarse Upper
open Upper.Units Upper.Network
variable {k : Kit} {i : Bool} {vs : List Nat} {a : Dual} {j l n v : Nat}
variable {x : Cell} {u : Post} {m : Mark}

theorem stamped (h : k.raw.Stamped j x) : Printed k.drawing k.plan k.size x j := by
  obtain ⟨p,q,w,ink,_⟩ := h
  exact ⟨p,q,w,ink⟩

theorem Dot.no_box (h : k.Ready n) (e : Dot k i j x) (t : k.raw.Stamped l x) : False := by
  rcases e with ⟨_,star⟩ | ⟨u,mark,gap⟩
  · exact h.frame.clear (i := i) (.inr star) (stamped t)
  exact gap.not_box h mark t

theorem Dot.only (h : k.Ready n) (e : Dot k i j x) (e' : Dot k i l x) : j = l := by
  rcases e with ⟨r,star⟩ | ⟨u,mark,gap⟩ <;>
    rcases e' with ⟨r',star'⟩ | ⟨w,mark',gap'⟩
  · exact r.trans r'.symm
  · exact False.elim (h.frame.no_overlap (i := i) (.inr star)
      (h.post _ _ mark').2.2.1 gap')
  · exact False.elim (h.frame.no_overlap (i := i) (.inr star')
      (h.post _ _ mark).2.2.1 gap)
  obtain ⟨_,part,ok,_⟩ := h.post _ _ mark
  obtain ⟨_,part',ok',_⟩ := h.post _ _ mark'
  exact gap.exclusive h.frame part part' ok ok' gap'


namespace Assembly

theorem origin (d : Assembly k i vs a) (h : k.Ready n) (hj : j ∈ k.ids) (hit : Has (a.bank j) x) :
    k.raw.Stamped j x ∨ Dot k i j x := by
  obtain ⟨e,mem,inside⟩ := hit
  cases e with
  | dot y =>
    change x = y at inside
    subst y
    exact .inr (d.dots j hj x mem)
  | box m => exact .inl (h.stamped j hj m ((d.fixed j hj m).mp mem) x inside)

theorem materials (d : Assembly k i vs a) (h : k.Ready n) (hj : j ∈ k.ids) (hl : l ∈ k.ids)
    (left : Has (a.bank j) x) (right : Has (a.bank l) x) : j = l := by
  rcases d.origin h hj left with tx | dx <;> rcases d.origin h hl right with ty | dy
  · exact h.frame.unique (stamped tx) (stamped ty)
  · exact False.elim (dy.no_box h tx)
  · exact False.elim (dx.no_box h ty)
  exact dx.only h dy

theorem spare (d : Assembly k i vs a) (h : k.Ready n) (hj : j ∈ k.ids)
    (root : Corridor k.plan i x) (hit : Has (a.bank j) x) : False := by
  rcases d.origin h hj hit with t | ⟨_,star⟩ | ⟨_,code,gap⟩
  · exact h.frame.clear (i := i) (.inl root) (stamped t)
  · exact root.stars star
  exact h.frame.no_overlap (i := i) (.inl root) (h.post _ _ code).2.2.1 gap

theorem packed (d : Assembly k i vs a) (h : k.Ready n) :
    Units.Packed (a.material k.plan i) := by
  rw [Dual.material,pack_cat]
  refine ⟨Corner.fork_packed (Corner.sizes k.plan i) i,?_,?_⟩
  · exact collect_pack h.frame.distinct d.own (fun _ hj _ hl diff _ hx hy =>
      diff (d.materials h hj hl hx hy))
  intro x root hit
  obtain ⟨j,hj,used⟩ := collect_has.mp hit
  exact d.spare h hj root used

end Assembly


namespace Assembly

theorem clear (d : Assembly k i vs a) (h : k.Ready n) (real : k.drawing.real v)
    (zone : (a.chart v).zone k.plan.D x) : ¬ Has (a.material k.plan i) x := by
  have z := (assembly_zone d real).mp zone
  intro hit
  rcases has_cat.mp hit with root | others
  · exact h.frame.no_reserved (i := i) real z (.inl root)
  obtain ⟨j,hj,mem⟩ := collect_has.mp others
  rcases d.origin h hj mem with t | ⟨_,star⟩ | ⟨_,code,gap⟩
  · exact h.frame.no_tube real z (stamped t)
  · exact h.frame.no_reserved (i := i) real z (.inr star)
  exact h.frame.no_gap z (h.post _ _ code).2.2.1 gap

theorem no_tip (d : Assembly k i vs a) (h : k.Ready n) (hj : j ∈ k.ids)
    (hit : Has (a.bank j) x) : ¬ Adj corner0 x := by
  rcases d.origin h hj hit with t | ⟨_,star⟩ | ⟨_,code,gap⟩
  · exact h.frame.no_first (stamped t)
  · exact star.no_first
  exact gap.no_first (h.post _ _ code).2.2.1

theorem all_on (d : Assembly k i vs a) (h : k.Ready n) (s : Forge.Spec k n)
    (hit : Has (a.material k.plan i) x) : On n x := by
  rcases has_cat.mp hit with root | others
  · exact reserved_on (i := i) s (.inl root)
  obtain ⟨j,hj,e,mem,inside⟩ := collect_has.mp others
  cases e with
  | box m => exact h.fit j hj m ((d.fixed _ hj _).mp mem) x inside
  | dot y =>
    change x = y at inside
    subst y
    rcases d.dots j hj x mem with ⟨_,star⟩ | ⟨_,code,gap⟩
    · exact reserved_on (i := i) s (.inr star)
    exact gap_on s code gap

#print axioms packed
#print axioms clear
#print axioms all_on
end Assembly

end Grid
