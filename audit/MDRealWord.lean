-- SPDX-License-Identifier: MIT
-- Follows 保存每一步的实际空格位置，保留给定步字，不只证明存在同长路。
import MDRealSim
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
namespace MDJoin
open MDVisit MDScene ClearRows Parking Belt.Reversed OptimalSearch
variable {n k : Nat} {s t : Stock} {a b c : Cell} {w u : Word}
    {X Y Z : Normal n} {loose : Bool}

inductive Follows (n : Nat) : Normal n → Word → Normal n → Prop
  | nil {X} : Follows n X [] X
  | cons {X Y Z a b w} (edge : RealEdge n X Y)
      (start : X.2=turn n a) (stop : Y.2=turn n b) (tail : Follows n Y w Z) :
      Follows n X ((a,b)::w) Z

theorem Follows.walk (p : Follows n X w Z) : Walk (RealEdge n) X w.length Z := by
  induction p with
  | nil => exact .root
  | cons edge _ _ _ ih => exact Walk.cons edge ih

theorem Follows.concat (p : Follows n X w Y) (q : Follows n Y u Z) :
    Follows n X (w++u) Z := by
  induction p with
  | nil => exact q
  | cons edge start stop _ ih => exact .cons edge start stop (ih q)

theorem word_of_walk (p : Walk (RealEdge n) X k Z) :
    ∃ w, w.length=k ∧ Follows n X w Z := by
  induction p with
  | root => exact ⟨[],rfl,.nil⟩
  | @snoc k Y Z _ edge ih =>
    obtain ⟨w,len,q⟩ := ih
    refine ⟨w++[(turn n Y.2,turn n Z.2)],by simp [len],q.concat ?_⟩
    exact .cons edge (turn_twice _ _).symm (turn_twice _ _).symm .nil

theorem Sim.follow (h : Sim s a X) (tr : Trail a w (0,0))
    (p : Play loose s w t) (done : Settled t) :
    Follows n X w (rowGoal n) := by
  induction p generalizing X a with
  | nil =>
    cases tr
    have eq := h.done done
    rw [eq]
    exact .nil
  | cons act _ ih =>
    cases tr with
    | cons tail =>
      obtain ⟨near,_,z,hit,_⟩ := act
      obtain ⟨Y,e,stop,ok⟩ := h.slide near hit
      exact .cons e h.blank stop (ih ok tail done)

theorem BoardOK.forward_word (h : BoardOK n s) (tr : Trail (0,0) w (0,0))
    (p : Play loose s w t) (done : Settled t) :
    Follows n (board n s) w (rowGoal n) := h.sim.follow tr p done

theorem BoardOK.forward (h : BoardOK n s) (tr : Trail (0,0) w (0,0))
    (p : Play true s w t) (done : Settled t) :
    Walk (RealEdge n) (board n s) w.length (rowGoal n) := (h.forward_word tr p done).walk

-- 如果一步使总分下降，则实际移动的那一张牌的距离恰下降一。
theorem moved_decreases (edge : RealEdge n X Y)
    (dec : Geo.score n X=Geo.score n Y+1)
    (i : Number n) (m : X.1 i=Y.2) :
    Geo.weight (rowGoal n) Y i+1=Geo.weight (rowGoal n) X i := by
  let A := Geo.weight (rowGoal n) X
  let B := Geo.weight (rowGoal n) Y
  have same (j : Number n) (diff : j≠i) : A j=B j := by
    have off : X.1 j≠Y.2 := fun e => diff (edge.1.unique _ _ (e.trans m.symm))
    simp [A,B,Geo.weight,edge.2.2.2.1,scatter,off]
  have q := Belt.transfer A B _ (Geo.clean_labels n) i (Geo.complete_labels n i) same
  change Geo.score n X+B i=Geo.score n Y+A i at q
  change B i+1=A i
  omega

theorem Sim.extract (h : Sim s a X) (edge : RealEdge n X Y)
    (stop : Y.2=turn n b) (dec : Geo.score n X=Geo.score n Y+1) :
    Step false s a b ∧ Sim (move s a b) b Y := by
  obtain ⟨i,m⟩ := edge.2.2.2.2
  have loc : locate s (home n i)=b :=
    turn_inj ((h.corr i).symm.trans (m.trans stop))
  have aeq : Y.1 i=turn n a := by
    rw [edge.2.2.2.1,scatter,if_pos m,h.blank]
  have beq : X.1 i=turn n b := m.trans stop
  have gain := moved_decreases edge dec i m
  change Geo.md (cell n i) (Y.1 i)+1=Geo.md (cell n i) (X.1 i) at gain
  rw [aeq,beq,←turn_home n i,turn_md,turn_md] at gain
  have hit : (b,home n i)∈s := by
    rcases locate_cases h.fresh (home n i) with m|⟨_,e⟩
    · rwa [loc] at m
    have eq : b=home n i := loc.symm.trans e
    rw [eq] at gain
    simp [md] at gain
  have near := edge.2.2.1
  rw [h.blank,stop] at near
  exact ⟨⟨turn_adj.mp near,h.vacant,_,hit,.inr gain⟩,h.next hit edge stop⟩

end MDJoin
#print axioms MDJoin.BoardOK.forward_word
#print axioms MDJoin.BoardOK.forward
#print axioms MDJoin.Sim.extract
