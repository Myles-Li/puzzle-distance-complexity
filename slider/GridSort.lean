-- SPDX-License-Identifier: MIT
import GridHamming

/-!
按逻辑位序重排普通方块。任意走法的下界、可行走法的静态证书及费用
对这种重排不变。四块根头保留在最前。
-/
namespace Grid
open TileCharge Physical Upper.Network

def sorted (d : RootPlan) (ms : List Mark) : RootPlan := {d with body := ms}

structure Permutes (d : RootPlan) (ms : List Mark) : Prop where
  members : ∀ t, t ∈ ms ↔ t ∈ d.body
  once : Unique (ms.map Mark.lo)

variable {d : RootPlan} {ms : List Mark} {n : Nat} {β : Pos n} {B : Board n}
  {i : Bool} {a : Dual} {vs : List Nat}

def caps (d : RootPlan) := [(d.head false).U,(d.head false).N,
  (d.head true).U,(d.head true).N]

namespace Permutes
variable (p : Permutes d ms)

theorem marks (p : Permutes d ms) (t : Mark) : t ∈ (sorted d ms).marks ↔ t ∈ d.marks := by
  change t ∈ caps d ++ ms ↔ t ∈ caps d ++ d.body
  rw [concat_member,concat_member,p.members]

theorem fresh (p : Permutes d ms) (old : Unique (coverList d.marks)) :
    Unique (coverList (sorted d ms).marks) := by
  apply cover_sublist old (fun _ => (p.marks _).mp)
  have single := head_uniqueness old
  change Unique ((caps d ++ d.body).map Mark.lo) at single
  change Unique ((caps d ++ ms).map Mark.lo)
  rw [List.map_append] at single ⊢
  refine unique_append _ _ (peel _ _ single).1 p.once ?_
  intro x hx hit
  obtain ⟨t,ht,hx'⟩ := List.mem_map.mp hit
  exact separate single hx (List.mem_map.mpr ⟨t,(p.members _).mp ht,hx'⟩)

theorem heads (p : Permutes d ms) (h : HeadStatic d i) : HeadStatic (sorted d ms) i := by
  refine ⟨h.corner,h.ub,h.nb,h.own,h.near,h.star,?_⟩
  intro x c tag lim
  obtain ⟨m,hm,more⟩ := h.edge x c tag lim
  exact ⟨m,(p.members _).mpr hm,more⟩

theorem static (p : Permutes d ms) (h : RootStatic d β B) : RootStatic (sorted d ms) β B := by
  refine ⟨h.home,h.bias,h.total,h.distinct,h.free,h.fixed,
    fun _ hm => h.square _ ((p.marks _).mp hm),
    fun _ hm => h.covered _ ((p.marks _).mp hm),p.fresh h.unique,h.known,
    ?_,h.apart,h.corner,h.split,h.layout,fun i => p.heads (h.caps i),
    ⟨fun _ hm => h.switches.door _ ((p.members _).mp hm),
      fun _ _ hm hk => h.switches.separate _ _ ((p.members _).mp hm) ((p.members _).mp hk)⟩,
    fun _ hm => h.switch_away _ ((p.members _).mp hm),
    fun _ hm => h.switch_main _ ((p.members _).mp hm),?_⟩
  · intro j hj
    obtain ⟨m,hm,t⟩ := h.witness _ hj
    exact ⟨m,(p.marks _).mpr hm,t⟩
  obtain ⟨pic,bits,g⟩ := h.charts
  exact ⟨pic,fun _ hm => bits _ ((p.members _).mp hm),g⟩

end Permutes

namespace Permutes
variable (p : Permutes d ms)

theorem dual (p : Permutes d ms) (h : a.Static d i vs n) :
    a.Static (sorted d ms) i vs n := by
  refine ⟨?_,h.setup,?_,h.free,h.quiet,h.headsFixed,h.fees,h.noTip,h.noStar⟩
  · have t := h.heads
    exact ⟨t.mid,t.bend,t.core,t.face,t.foot,t.trunk,t.chosen,t.other,t.domain⟩
  intro q
  exact (h.list q).trans (p.marks _).symm

theorem cover (p : Permutes d ms)
    (old : ∀ x, d.tube x ≠ none → ∃ t, t ∈ d.marks ∧ x ∈ t.labels) :
    ∀ x, (sorted d ms).tube x ≠ none → ∃ t, t ∈ (sorted d ms).marks ∧ x ∈ t.labels := by
  intro x hx
  obtain ⟨m,hm,loc⟩ := old x hx
  exact ⟨m,(p.marks _).mpr hm,loc⟩

theorem count (p : Permutes d ms) (uniq : Unique (coverList d.marks)) (f : Mark → Bool) :
    flaggedCount f ms = flaggedCount f d.body := by
  have ok := p.fresh uniq
  change Unique (coverList (caps d ++ d.body)) at uniq
  change Unique (coverList (caps d ++ ms)) at ok
  rw [cover_append] at uniq ok
  exact flags_reorder _ _ _ (peel _ _ ok).2 (peel _ _ uniq).2 p.members

theorem size (p : Permutes d ms) (uniq : Unique (coverList d.marks)) :
    (sorted d ms).marks.length = d.marks.length := by
  have all : ∀ vs, flaggedCount (fun _ => true) vs = List.length vs := by
    intro vs
    induction vs with
    | nil => rfl
    | cons t vs ih => simp [flaggedCount,ih,Nat.add_comm]
  rw [← all,← all]
  exact flags_reorder _ _ _ (p.fresh uniq) uniq p.marks

theorem cost (p : Permutes d ms) (uniq : Unique (coverList d.marks)) :
    (sorted d ms).cost i vs = d.cost i vs := by
  have len : (sorted d ms).base = d.base := congrArg (fun t => 6*t) (p.size uniq)
  rw [RootPlan.cost,RootPlan.cost,len]
  have eq : (sorted d ms).sw.distance vs (sorted d ms).body = d.sw.distance vs d.body :=
    p.count uniq _
  rw [eq]
  rfl

theorem upper (p : Permutes d ms) (uniq : Unique (coverList d.marks)) (up : TreeUpper d β B) :
    TreeUpper (sorted d ms) β B := by
  intro i vs h
  rw [p.cost uniq]
  exact up i vs h

#print axioms static
#print axioms dual
#print axioms cost
#print axioms upper
end Permutes

end Grid
