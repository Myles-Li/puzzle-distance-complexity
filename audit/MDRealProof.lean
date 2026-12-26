-- SPDX-License-Identifier: MIT
-- 任意真实解的松弛量为非负偶数。松弛量为零时，同一条空格轨迹
-- 给出只走稀疏牌表、逐步降低曼哈顿和的运行。
import MDRealWord
import MDMetric
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
namespace MDJoin
open MDVisit ClearRows Parking Belt.Reversed OptimalSearch
variable {n k : Nat} {s t : Stock} {a b c : Cell} {w : Word} {X Y : Normal n}

theorem Sim.strict (h : Sim s a X) (p : Follows n X w (rowGoal n))
    (eq : w.length=Geo.score n X) :
    Trail a w (0,0) ∧ ∃ t, Play false s w t ∧ Settled t := by
  induction w generalizing s a X with
  | nil =>
    cases p
    obtain ⟨e,done⟩ := h.endgame
    exact ⟨by rw [e]; exact .nil,s,.nil,done⟩
  | cons e w ih =>
    cases p with
    | @cons X Y Z x y _ edge start stop tail =>
      have same : a=x := turn_inj (h.blank.symm.trans start)
      subst x
      have low := Geo.score_le tail.walk
      have le := Geo.score_step edge
      rw [List.length_cons] at eq
      obtain ⟨step,sim⟩ := h.extract edge stop (by omega)
      obtain ⟨route,t,play,done⟩ := ih sim tail (by omega)
      exact ⟨.cons route,t,.cons step play,done⟩

theorem BoardOK.reverse_word (h : BoardOK n s)
    (p : Follows n (board n s) w (rowGoal n)) (eq : w.length=amount s) :
    Trail (0,0) w (0,0) ∧ ∃ t, Play false s w t ∧ Settled t :=
  h.sim.strict p (eq.trans h.score.symm)

theorem BoardOK.parity (h : BoardOK n s)
    (p : Walk (RealEdge n) (board n s) k (rowGoal n)) :
    ∃ r, k=amount s+2*r := by
  obtain ⟨r,c⟩ := StandardMD.gap p
  rw [h.score] at c
  exact ⟨r,c⟩

theorem BoardOK.reverse (h : BoardOK n s)
    (p : Walk (RealEdge n) (board n s) k (rowGoal n)) :
    (∃ r, k=amount s+2*r) ∧
    (k=amount s → ∃ w t, w.length=k ∧ Trail (0,0) w (0,0) ∧
      Play false s w t ∧ Settled t) := by
  refine ⟨h.parity p,?_⟩
  intro eq
  obtain ⟨w,len,q⟩ := word_of_walk p
  obtain ⟨route,t,steps,done⟩ := h.reverse_word q (len.trans eq)
  exact ⟨w,t,len,route,steps,done⟩

theorem BoardOK.exact_iff (h : BoardOK n s) :
    Walk (RealEdge n) (board n s) (amount s) (rowGoal n) ↔
    ∃ w t, w.length=amount s ∧ Trail (0,0) w (0,0) ∧ Play false s w t ∧ Settled t := by
  constructor
  · intro p
    exact (h.reverse p).2 rfl
  rintro ⟨w,t,len,route,p,done⟩
  rw [← len]
  exact (h.forward_word route p done).walk

end MDJoin
#print axioms MDJoin.BoardOK.solid
#print axioms MDJoin.BoardOK.score
#print axioms MDJoin.BoardOK.short
#print axioms MDJoin.BoardOK.forward
#print axioms MDJoin.BoardOK.reverse_word
#print axioms MDJoin.BoardOK.reverse
#print axioms MDJoin.BoardOK.exact_iff
