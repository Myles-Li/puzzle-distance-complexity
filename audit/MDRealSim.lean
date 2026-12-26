-- SPDX-License-Identifier: MIT
-- 逐步关系不假定棋盘空格在角上。未列入牌表的牌在整个对应轨迹中归位。
import MDRealStart
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
namespace MDJoin
open MDVisit MDScene ClearRows Parking Belt.Reversed
variable {n : Nat} {s t : Stock} {x y z a b : Cell} {X Y : Normal n} {i : Number n}

structure Sim (s : Stock) (a : Cell) (X : Normal n) : Prop where
  solid : Belt.Solid n X
  blank : X.2=turn n a
  fresh : Fresh (s.map Prod.snd)
  real : ∀ z, z∈s.map Prod.snd → ∃ i, home n i=z
  corr : ∀ i, X.1 i=turn n (locate s (home n i))

theorem BoardOK.sim (h : BoardOK n s) : Sim s (0,0) (board n s) :=
  ⟨h.solid,(turn_empty _).symm,h.targetFresh,
   fun _ hit => home_full (h.destination hit).1 (h.destination hit).2,fun _ => rfl⟩

theorem Sim.rep (h : Sim s a X) (hit : (x,z)∈s) :
    ∃ i, home n i=z ∧ X.1 i=turn n x := by
  obtain ⟨i,hi⟩ := h.real _ (snd_hit hit)
  exact ⟨i,hi,by rw [h.corr,hi,locate_hit h.fresh hit]⟩

theorem Sim.vacant (h : Sim s a X) : Vacant s a := by
  intro z m
  obtain ⟨i,_,eq⟩ := h.rep m
  exact h.solid.1.apart i (eq.trans h.blank.symm)

theorem Sim.done (h : Sim s (0,0) X) (ok : Settled s) : X=rowGoal n := by
  apply Prod.ext
  · funext i
    rw [h.corr]
    have eq : locate s (home n i)=home n i := by
      rcases locate_cases h.fresh (home n i) with m|⟨_,e⟩
      · exact ok _ _ m
      exact e
    rw [eq,turn_home]
    rfl
  exact h.blank.trans (turn_empty n)

theorem Sim.endgame (h : Sim s a (rowGoal n)) : a=(0,0) ∧ Settled s := by
  refine ⟨turn_inj (h.blank.symm.trans (turn_empty n).symm),?_⟩
  intro x z m
  obtain ⟨i,hi,e⟩ := h.rep m
  exact (turn_inj (e.symm.trans (turn_home n i).symm)).trans hi

theorem move_targets (s : Stock) (a b : Cell) :
    (move s a b).map Prod.snd=s.map Prod.snd := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    obtain ⟨x,z⟩ := e
    simp only [move,List.map_cons] at ih ⊢
    split <;> simp [ih]

theorem moved_hit (m : (x,z)∈s) (a b : Cell) :
    ((if x=b then a else x),z)∈move s a b := by
  refine List.mem_map.mpr ⟨(x,z),m,?_⟩
  dsimp only
  split <;> rfl

theorem Sim.next (h : Sim s a X) (hit : (b,z)∈s)
    (edge : RealEdge n X Y) (target : Y.2=turn n b) : Sim (move s a b) b Y := by
  have valid := edge.2.1
  have step := edge.2.2.1
  have swap := edge.2.2.2.1
  have eq : Belt.next X Y.2=Y := Prod.ext swap.symm rfl
  have good := (h.solid.take valid step).2
  rw [eq] at good
  have fresh : Fresh ((move s a b).map Prod.snd) := by rw [move_targets]; exact h.fresh
  refine ⟨good,target,fresh,by rw [move_targets]; exact h.real,?_⟩
  intro i
  rw [swap,scatter,h.corr,h.blank,target]
  rcases locate_cases h.fresh (home n i) with m|⟨off,e⟩
  · rw [locate_hit fresh (moved_hit m a b)]
    by_cases moved : locate s (home n i)=b
    · simp [moved]
    have ne : turn n (locate s (home n i))≠turn n b := fun eq => moved (turn_inj eq)
    simp [ne,moved]
  have absent : home n i∉(move s a b).map Prod.snd := by rwa [move_targets]
  rw [locate_none absent,e]
  have ne : turn n (home n i)≠turn n b := by
    intro eq
    obtain ⟨j,hj,m⟩ := h.rep hit
    have iEq := h.solid.1.unique i j (by rw [h.corr,e,eq,m])
    apply off
    rw [iEq,hj]
    exact snd_hit hit
  rw [if_neg ne]

theorem Sim.slide (h : Sim s a X) (near : md a b=1) (hit : (b,z)∈s) :
    ∃ Y, RealEdge n X Y ∧ Y.2=turn n b ∧ Sim (move s a b) b Y := by
  obtain ⟨i,_,e⟩ := h.rep hit
  have valid : InBoard n (turn n b) := e ▸ h.solid.1.labeled i
  have adj : Adj X.2 (turn n b) := by rw [h.blank]; exact turn_adj.mpr near
  have edge := (h.solid.take valid adj).1
  exact ⟨_,edge,rfl,h.next hit edge rfl⟩

end MDJoin
#print axioms MDJoin.Sim.next
#print axioms MDJoin.Sim.slide
