-- SPDX-License-Identifier: MIT
-- 含两个可能的内接段的完整桥，按上游至下游定向。
import RibbonAttach
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
namespace RibbonLayout.Bridge
open TileCharge Path
variable {m i c j h : Nat} {cs : List Nat} {k l : Fin 4} {s t : Port} {p : Cell} {a b : Bool}

theorem front_start (g : Schedule m cs) (hs : s.Valid m cs.length) (k : Fin 4) :
    (front cs k s).start=fullStart cs k s := by
  cases s with
  | frame j => exact wire_start g hs k
  | box h b => rw [front,join_start]; exact (stub_nice _ _ _ _ _).start

theorem front_finish (g : Schedule m cs) (hs : s.Valid m cs.length) (k : Fin 4) :
    (front cs k s).finish=sink cs k (target cs s) := by
  cases s with
  | frame j => exact wire_finish g hs k
  | box h b => rw [front,join_finish (stub_join_start g hs b k)]; exact wire_finish g hs k

theorem front_simple (g : Schedule m cs) (hs : s.Valid m cs.length) (k : Fin 4) :
    (front cs k s).Simple := by
  cases s with
  | frame j => exact wire_simple g hs k
  | box h b =>
    apply (stub_nice _ _ _ _ _).simple.join (wire_simple g hs k) (stub_join_start g hs b k)
    intro p a w
    rw [(stub_nice _ _ _ _ _).finish,stub_end]
    exact sleeve_wire g hs hs ⟨h,b,rfl,a⟩ w

theorem front_has (g : Schedule m cs) (hs : s.Valid m cs.length) :
    (front cs k s).Has p ↔ (wire cs k s).Has p ∨ Sleeve cs k s true p := by
  cases s with
  | frame j => simp [front,Sleeve]
  | box h b =>
    rw [front,join_has (stub_join_start g hs b k)]
    simp [Sleeve,and_assoc,or_comm]

theorem extend_meet (g : Schedule m cs) (hs : s.Valid m cs.length) (k : Fin 4)
    (e : target cs s=.box h b) :
    (front cs k s).finish=(stub cs k h b false).rev.start := by
  rw [front_finish g hs,e,rev_start,(stub_nice _ _ _ _ _).finish,stub_end]; rfl

theorem full_start (g : Schedule m cs) (hs : s.Valid m cs.length) (k : Fin 4) :
    (full cs k s).start=fullStart cs k s := by
  unfold full
  cases target cs s <;> simp [join_start,front_start g hs]

theorem full_finish (g : Schedule m cs) (hs : s.Valid m cs.length) (k : Fin 4) :
    (full cs k s).finish=fullFinish cs k (target cs s) := by
  unfold full
  cases e : target cs s with
  | frame j => simp [front_finish g hs,e,sink,targetAt,fullFinish]
  | box h b =>
    simp only
    rw [join_finish (extend_meet g hs k e),rev_finish]
    exact (stub_nice _ _ _ _ _).start

theorem full_simple (g : Schedule m cs) (hs : s.Valid m cs.length) (k : Fin 4) :
    (full cs k s).Simple := by
  unfold full
  cases e : target cs s with
  | frame j => exact front_simple g hs k
  | box h b =>
    apply (front_simple g hs k).join (stub_nice _ _ _ _ _).simple.rev (extend_meet g hs k e)
    intro p u v
    rw [rev_has] at v
    have z : Sleeve cs k (target cs s) false p := ⟨h,b,e,v⟩
    rcases (front_has g hs).mp u with w|q
    · rw [front_finish g hs]
      exact sleeve_wire g (target_valid g hs) hs z w
    have bad := (sleeve_disjoint q z).2.2
    contradiction

theorem full_has (g : Schedule m cs) (hs : s.Valid m cs.length) :
    (full cs k s).Has p ↔
      ((wire cs k s).Has p ∨ Sleeve cs k s true p) ∨ Sleeve cs k (target cs s) false p := by
  unfold full
  cases e : target cs s with
  | frame j => simp [front_has g hs,Sleeve]
  | box h b =>
    simp only
    rw [join_has (extend_meet g hs k e),rev_has,front_has g hs]
    simp [Sleeve,and_assoc]

theorem front_length (cs : List Nat) (s : Port) (k : Fin 4) :
    2≤(front cs k s).len := by
  cases s with
  | frame j =>
    simp only [front,wire_frame,join_len]
    exact Nat.le_trans (by decide : 2≤((layerY 0)-yTop).toNat) (Nat.le_add_right _ _)
  | box h b =>
    simp only [front,join_len]
    exact Nat.le_trans (stub_nice _ _ _ _ _).length (Nat.le_add_right _ _)

theorem full_length (cs : List Nat) (s : Port) (k : Fin 4) :
    2≤(full cs k s).len := by
  unfold full
  cases target cs s
  · exact front_length cs s k
  exact Nat.le_trans (front_length cs s k) (Nat.le_add_right _ _)

def endpoint (cs : List Nat) (s : Port) (d : Bool) := if d then s else target cs s
theorem endpoint_valid (g : Schedule m cs) (hs : s.Valid m cs.length) (d : Bool) :
    (endpoint cs s d).Valid m cs.length := by
  cases d
  · exact target_valid g hs
  exact hs

theorem full_cases (g : Schedule m cs) (hs : s.Valid m cs.length)
    (p0 : (full cs k s).Has p) :
    (wire cs k s).Has p ∨ ∃ d, Sleeve cs k (endpoint cs s d) d p := by
  rcases (full_has g hs).mp p0 with (w|u)|v
  · exact Or.inl w
  · exact Or.inr ⟨true,u⟩
  exact Or.inr ⟨false,v⟩

theorem full_vs_wire (g : Schedule m cs) (hs : s.Valid m cs.length) (ht : t.Valid m cs.length)
    (p0 : (full cs k s).Has p) (q0 : (wire cs l t).Has p) : s=t ∧ k=l := by
  apply wire_disjoint g hs ht _ q0
  rcases full_cases g hs p0 with w|⟨d,u⟩
  · exact w
  rw [sleeve_wire g (endpoint_valid g hs d) ht u q0]
  cases d
  · rw [endpoint,rim,if_neg (by decide : ¬false=true),if_neg (by decide : ¬false=true),
         ← wire_finish g hs]; exact has_finish _
  change (wire cs k s).Has (source cs k s)
  rw [← wire_start g hs]; exact has_start _

theorem full_disjoint (g : Schedule m cs) (hs : s.Valid m cs.length) (ht : t.Valid m cs.length)
    (p0 : (full cs k s).Has p) (q0 : (full cs l t).Has p) : s=t ∧ k=l := by
  rcases full_cases g hs p0 with w|⟨d,u⟩
  · have e := full_vs_wire g ht hs q0 w
    exact ⟨e.1.symm,e.2.symm⟩
  rcases full_cases g ht q0 with v|⟨d',r⟩
  · exact full_vs_wire g hs ht p0 v
  obtain ⟨eq,kl,rfl⟩ := sleeve_disjoint u r
  refine ⟨?_,kl⟩
  cases d
  · exact target_inj g hs ht eq
  exact eq

end RibbonLayout.Bridge
#print axioms RibbonLayout.Bridge.full_simple
#print axioms RibbonLayout.Bridge.full_length
#print axioms RibbonLayout.Bridge.full_start
#print axioms RibbonLayout.Bridge.full_finish
#print axioms RibbonLayout.Bridge.full_disjoint
