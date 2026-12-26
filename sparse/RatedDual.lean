-- 带等级的两组槽按互补时钟接合。实体行列允许按当前事件编号变化。
import sparse.RatedBank
import sparse.ExactMove
namespace Rated
open SlideCore SlideNet RatedLine SharedLine.Spot
open SharedLine (Spot total total_mono)
structure Stage where
  h : Map
  v : Map
  blank : Nat → Cell
  hfee : Rate
  vfee : Rate
  bend : Nat

structure Good (n N H V : Nat) (safe : Cell → Prop)
    (sh : Spec) (dh : Nat → Nat) (sv : Spec) (dv : Nat → Nat) (t : Nat) (g : Stage) : Prop where
  horiz : Bank n N H g.hfee safe sh dh g.h
  vert : Bank n N V g.vfee safe sv dv g.v
  common : ∀ x y, Valid N H x → Valid N V y → g.h x = g.v y →
    ∃ i j, x = slot i ∧ y = slot j ∧ i+j=N
  start : t<N → g.blank t = g.v (slot t)
  stop : ∀ a, t+a+1=N → g.blank (t+1) = g.h (slot a)
  turn : ∀ a, t+a+1=N →
    Aux n safe (g.v (wire (sv t))) (g.h (wire (sh a))) g.bend

variable {n N H V K a t : Nat} {safe : Cell → Prop} {S T : Rate}
  {sh sv : Spec} {dh dv : Nat → Nat} {h v : Map} {g : Stage} {A B C D E : Board}

def Apart (b c : Map) (N L M : Nat) : Prop :=
  ∀ x y, Valid N L x → Valid N M y → b x = c y →
    ∃ i j, x = slot i ∧ y = slot j ∧ i+j=N

theorem Apart.flip (g : Apart h v N H V) : Apart v h N V H := by
  intro x y ex ey eq
  obtain ⟨i,j,hi,hj,sum⟩ := g y x ey ex eq.symm
  exact ⟨j,i,hj,hi,by omega⟩

theorem Apart.far (g : Apart h v N H V) (clock : t+a+1=N)
    {x : Spot} (hx : Valid N H x) (px : Past (a+1) x) : Far v V t (h x) := by
  constructor
  · intro i lo hi eq
    obtain ⟨_,_,_,bad,_⟩ := g x (wire i) hx ⟨lo,hi⟩ eq
    contradiction
  · intro j le eq
    obtain ⟨i,q,hi,hq,sum⟩ := g x (slot j) hx (by change j < N; omega) eq
    have jq := Spot.slot.inj hq
    subst x
    change i < a+1 at px
    omega

theorem Bank.from_slot {b : Map} {L : Nat} {s : Spec} {d : Nat → Nat}
    (g : Bank n N L S safe s d b) (ht : t < N) :
    Valid N L (wire (s t)) :=
  segment_valid g.bounds ht (by omega) (g.bounds t ht).2.1

theorem Bank.not_start {b : Map} {L : Nat} {s : Spec} {d : Nat → Nat}
    (g : Bank n N L S safe s d b) (ht : t < N) {j : Nat} (hj : j < t) :
    b (pos s d (t+1) (slot j)) ≠ b (wire (s t)) := by
  intro eq
  have v := pos_valid g.bounds (x:=slot j) (show j < N by omega) ht
  have same := g.inj _ _ v (g.from_slot ht) eq
  rw [← inserted s d t] at same
  have ne := pos_inj (g.bounds.ord (t+1) ht) _ _ same
  have := Spot.slot.inj ne
  omega

theorem across_unchanged {b c : Map} {L M : Nat} {s s' : Spec} {d d' : Nat → Nat}
    (g : Bank n N L S safe s d b) (_other : Bank n N M T safe s' d' c)
    (split : Apart b c N L M) (clock : t+a+1=N)
    (act : Transfer N M safe s' d' c t A B) {j : Nat} (hj : j < a+1) :
    B (b (pos s d (a+1) (slot j))) = A (b (pos s d (a+1) (slot j))) := by
  have v := pos_valid g.bounds (x:=slot j) (show j < N by omega) (show a+1 ≤ N by omega)
  have p := only_past (g.bounds.ord (a+1) (by omega)) (x:=slot j) hj
  exact act.2 _ (g.clean _ v) (split.far clock v p)

theorem other_start {b c : Map} {L M : Nat} {s s' : Spec} {d d' : Nat → Nat}
    (g : Bank n N L S safe s d b) (other : Bank n N M T safe s' d' c)
    (split : Apart b c N L M) (clock : t+a+1=N) {j : Nat} (hj : j < a+1) :
    b (pos s d (a+1) (slot j)) ≠ c (wire (s' t)) := by
  have v := pos_valid g.bounds (x:=slot j) (show j < N by omega) (show a+1 ≤ N by omega)
  intro eq
  obtain ⟨_,_,_,bad,_⟩ := split _ _ v (other.from_slot (by omega)) eq
  contradiction

-- 两组不变量都只跟踪真实货物。输入库存不需额外假设。
structure Cargo (sh : Spec) (dh : Nat → Nat) (sv : Spec) (dv : Nat → Nat) (h v : Map)
    (goods : Nat → Cell) (a t : Nat) (A : Board) : Prop where
  waiting : ∀ j, j < a → A (h (pos sh dh a (slot j))) = goods (t+a-1-j)
  shipped : ∀ j, j < t → A (v (pos sv dv t (slot j))) = goods j

variable {goods : Nat → Cell}


theorem cargo_step (w : Good n N H V safe sh dh sv dv t g)
    (clock : t+a+1=N) (old : Cargo sh dh sv dv g.h g.v goods (a+1) t A)
    (forward : Transfer N V safe sv dv g.v t A B)
    (handoff : Clean safe
      (swap (g.v (wire (sv t))) (g.h (wire (sh a))) B) E)
    (backward : Transfer N H safe sh dh g.h a D E) :
    Cargo sh dh sv dv g.h g.v goods a (t+1) D := by
  have parts : Apart g.h g.v N H V := w.common
  have clock' : a+t+1=N := by omega
  have hmove := fun {j} => across_unchanged w.horiz w.vert parts clock forward (j:=j)
  have vmove := fun {j} => across_unchanged w.vert w.horiz parts.flip clock' backward (j:=j)
  constructor
  · intro j hj
    rw [← backward.1 (slot j) (by change j < N; omega)]
    rw [handoff _ (w.horiz.clean _ (pos_valid w.horiz.bounds (x:=slot j)
        (show j<N by omega) (by omega))),sw_fixed _ (other_start w.horiz w.vert parts clock (by omega : j < a+1))
      (w.horiz.not_start (by omega) hj)]
    rw [hmove (j:=j) (by omega),old.waiting j (by omega)]
    congr 1
    omega
  · intro j hj
    rw [← vmove hj]
    by_cases eq : j = t
    · subst j
      have got := (hmove (j:=a) (by omega)).trans (old.waiting a (by omega))
      rw [inserted] at got
      rw [inserted,handoff _ (w.vert.clean _ (w.vert.from_slot (by omega))),sw_self,got]
      congr 1
      omega
    rw [handoff _ (w.vert.clean _ (pos_valid w.vert.bounds (x:=slot j)
        (show j<N by omega) (by omega))),sw_fixed _ (w.vert.not_start (by omega) (by omega : j < t))
      (other_start w.vert w.horiz parts.flip clock' hj)]
    rw [forward.1 (slot j) (by change j < N; omega),old.shipped j (by omega)]


noncomputable def eventCost (K N : Nat) (sh : Spec) (dh : Nat → Nat)
    (sv : Spec) (dv : Nat → Nat) (g : Stage) (t : Nat) :=
  bankPrice K g.vfee sv dv g.v t + K*g.bend + bankPrice K g.hfee sh dh g.h (N-1-t)

theorem actual_event (w : Good n N H V safe sh dh sv dv t g)
    (clock : t+a+1=N) (old : Cargo sh dh sv dv g.h g.v goods (a+1) t A) :
    ∃ D, Run n A D (g.blank t) (g.blank (t+1)) (eventCost 2992 N sh dh sv dv g t) ∧
      Cargo sh dh sv dv g.h g.v goods a (t+1) D := by
  obtain ⟨B,r1,fwd⟩ := w.vert.forward (by omega : t < N)
    local_transport.1 local_transport.2 A
  have turn_ne : g.v (wire (sv t)) ≠ g.h (wire (sh a)) := by
    intro eq
    obtain ⟨_,_,no,_⟩ := w.common _ _ (w.horiz.from_slot (by omega))
      (w.vert.from_slot (by omega)) eq.symm
    contradiction
  obtain ⟨E,r2,hit⟩ := local_jump local_transport.1
    (w.vert.clean _ (w.vert.from_slot (by omega))) (w.horiz.clean _ (w.horiz.from_slot (by omega)))
    turn_ne (w.turn a clock) B
  obtain ⟨D,r3,bwd⟩ := w.horiz.backward (by omega : a < N)
    local_transport.1 local_transport.2 E
  refine ⟨D,?_,cargo_step w clock old fwd hit bwd⟩
  rw [w.start (by omega),w.stop a clock,eventCost,show N-1-t=a from by omega]
  exact (r1.trans r2).trans r3

#print axioms actual_event
end Rated
