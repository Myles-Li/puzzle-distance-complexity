-- SPDX-License-Identifier: MIT
-- 端点归属与同色桥。先把所有非对角关联还原到唯一一片的局部点。
import TileBody
namespace Tiles.Map
open TileCharge Coarse
open Upper.Forge

variable {a : Map} {m : Int} {P i j k : Nat} {Q : Bool → Nat}
  {b c p q x y z : Cell} {u : Port}

theorem Verified.plain_symm (h : a.Verified m P Q) (e : a.Plain x y j) : a.Plain y x j := by
  obtain ⟨b,i,p,t,rfl,rfl⟩ := e
  rcases t with ⟨q,g,rfl⟩|⟨u,g,rfl,rfl⟩
  · exact ⟨b,i,q,Or.inl ⟨p,g.symm,rfl⟩,rfl,rfl⟩
  obtain ⟨k,lead,name⟩ := h.paired _ _ _ g
  refine ⟨_,k,u.flip.foot,Or.inr ⟨u.flip,lead,rfl,?_⟩,rfl,name.symm⟩
  simp

theorem Verified.cases_at (h : a.Verified m P Q) (e : (a.drawing P).At x y j) :
    a.Plain x y j ∨ (x=source ∧ y=elbow ∧ j=P) ∨ (y=source ∧ x=elbow ∧ j=P) := by
  rcases e with (w|t)|(w|t)
  · exact Or.inl w
  · exact Or.inr (Or.inl t)
  · exact Or.inl (h.plain_symm w)
  · exact Or.inr (Or.inr t)

theorem Verified.touch_of_arm (h : a.Verified m P Q) (w : a.Arm b i p y) :
    ∃ z, a.Touch b i p z := by
  rcases w with ⟨q,t,_⟩|⟨u,g,rfl,_⟩
  · exact ⟨q,t⟩
  · exact (h.term _ _ _ g).1

theorem Verified.limits (h : a.Verified m P Q) (w : a.Arm b i p y) :
    InRange m b ∧ Local p := by
  obtain ⟨q,t⟩ := h.touch_of_arm w
  have e := h.shape _ _ _ _ t
  exact ⟨e.1,e.2.1⟩

theorem Verified.ordinary (h : a.Verified m P Q) (w : a.Plain x y j) :
    Adj x y := by
  obtain ⟨b,i,p,g,rfl,_⟩ := w
  rcases g with ⟨q,t,rfl⟩|⟨u,_,rfl,rfl⟩
  · exact origin_adj b (h.shape _ _ _ _ t).2.2
  exact bridge_adj _ _

theorem Verified.from_local (h : a.Verified m P Q) (lp : Local p)
    (w : a.Plain (origin b p) y j) : ∃ i, a.Arm b i p y ∧ a.label b i=j := by
  obtain ⟨c,i,q,t,e,name⟩ := w
  obtain ⟨rfl,rfl⟩ := origin_inj lp (h.limits t).2 e
  exact ⟨i,t,name⟩

theorem Verified.arm_owner (h : a.Verified m P Q) (w : a.Arm b i p y)
    (v : a.Arm b k p y) : i=k := by
  have r := h.touch_of_arm w
  have s := h.touch_of_arm v
  rcases w with ⟨q,t,e⟩|⟨u,lead,rfl,_⟩
  · rcases v with ⟨z,o,f⟩|⟨u,lead,rfl,_⟩
    · have eq := origin_cancel (e.symm.trans f)
      subst z; exact h.owner _ _ _ _ _ t o
    · exact (h.term _ _ _ lead).2 _ _ t
  · obtain ⟨z,o⟩ := s
    exact ((h.term _ _ _ lead).2 _ _ o).symm

theorem Verified.normal_owner (h : a.Verified m P Q) (w : a.Plain x y j)
    (v : a.Plain x y k) : j=k := by
  obtain ⟨b,i,p,t,rfl,rfl⟩ := w
  obtain ⟨l,g,rfl⟩ := h.from_local (h.limits t).2 v
  rw [h.arm_owner t g]

theorem not_diag : ¬Adj source elbow ∧ ¬Adj elbow source := by
  unfold Adj source elbow; decide

theorem Verified.unit_plain (h : a.Verified m P Q) (w : (a.drawing P).At x y j)
    (adj : Adj x y) : a.Plain x y j := by
  rcases h.cases_at w with b|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩
  · exact b
  · exact False.elim (not_diag.1 adj)
  · exact False.elim (not_diag.2 adj)

theorem Verified.global_owner (h : a.Verified m P Q) (w : (a.drawing P).At x y j)
    (v : (a.drawing P).At x y k) : j=k := by
  by_cases e : Adj x y
  · exact h.normal_owner (h.unit_plain w e) (h.unit_plain v e)
  have only {l} (t : (a.drawing P).At x y l) : l=P := by
    rcases h.cases_at t with b|u|u
    · exact False.elim (e (h.ordinary b))
    · exact u.2.2
    · exact u.2.2
  exact (only w).trans (only v).symm

theorem Verified.source_tip (h : a.Verified m P Q) (w : a.Plain source y j) :
    (y=east ∧ j=Q false) ∨ (y=south ∧ j=Q true) := by
  rw [← zero_move source] at w
  obtain ⟨i,t,rfl⟩ := h.from_local source_local w
  rcases t with ⟨q,g,rfl⟩|⟨u,_,e,_⟩
  · rw [zero_move]
    exact h.start _ _ g
  exact False.elim ((port_at u).2.2.1 e.symm)

theorem Verified.elbow_tip (h : a.Verified m P Q) (w : a.Plain elbow y j) :
    (y=eastOf elbow ∨ y=southOf elbow) ∧ j=P := by
  rw [← zero_move elbow] at w
  obtain ⟨i,t,rfl⟩ := h.from_local elbow_local w
  rcases t with ⟨q,g,rfl⟩|⟨u,_,e,_⟩
  · rw [zero_move]
    exact h.bend _ _ g
  exact False.elim ((port_at u).2.2.2 e.symm)

theorem Verified.elbow_name (h : a.Verified m P Q) (w : (a.drawing P).At elbow y j) :
    j=P := by
  rcases h.cases_at w with t|t|t
  · exact (h.elbow_tip t).2
  · exact t.2.2
  · exact t.2.2

theorem Verified.away (h : a.Verified m P Q) (w : (a.drawing P).At x y j)
    (s : x≠source) (e : x≠elbow) : a.Plain x y j := by
  rcases h.cases_at w with t|t|t
  · exact t
  · exact False.elim (s t.1)
  · exact False.elim (e t.2.1)

theorem Verified.global_meet (h : a.Verified m P Q) (w : (a.drawing P).At x y j)
    (v : (a.drawing P).At x z k) (ne : j≠k) :
    x=source ∨ Grid.JunctionAt (a.drawing P) x := by
  by_cases s : x=source
  · exact Or.inl s
  have e : x≠elbow := by
    intro t; subst x
    exact ne ((h.elbow_name w).trans (h.elbow_name v).symm)
  have r := h.away v s e
  obtain ⟨b,i,p,t,rfl,rfl⟩ := h.away w s e
  obtain ⟨l,g,rfl⟩ := h.from_local (h.limits t).2 r
  obtain ⟨q,pq⟩ := h.touch_of_arm t
  obtain ⟨r,pr⟩ := h.touch_of_arm g
  rcases h.meet _ _ _ _ _ _ pq pr ne with ⟨rfl,rfl⟩|⟨m,real,eq,pos⟩
  · exact Or.inl (zero_move _)
  exact Or.inr ⟨m,real,by change origin _ _ = _; rw [eq,pos]⟩

#print axioms Verified.global_owner
#print axioms Verified.global_meet
end Tiles.Map

