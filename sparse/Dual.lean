-- 双向线路在同一空格上按时序接合。横线时间为 N−1−t，竖线时间为 t。
import sparse.Bank
namespace SlideNet
open SlideCore SharedLine SharedLine.Spot

structure Dual (n N H V S : Nat) (safe : Cell → Prop)
    (sh dh sv dv : Nat → Nat) (h v : Map) (blank : Nat → Cell) : Prop where
  horiz : Bank n N H S safe sh dh h
  vert : Bank n N V S safe sv dv v
  -- 已用和未用的槽按反方向编号，同一格只有在编号和为 N 时才能重合。
  common : ∀ x y, Valid N H x → Valid N V y → h x = v y →
    ∃ i j, x = slot i ∧ y = slot j ∧ i+j=N
  start : ∀ t, t < N → blank t = v (slot t)
  stop : ∀ t a, t+a+1=N → blank (t+1) = h (slot a)
  turn : ∀ t a, t+a+1=N →
    dist (v (wire (sv t))) (h (wire (sh a))) = 1

variable {n N H V S K a t : Nat} {safe : Cell → Prop}
  {sh dh sv dv : Nat → Nat} {h v : Map} {blank : Nat → Cell} {A B C D : Board}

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

theorem Bank.from_slot {b : Map} {L : Nat} {s d : Nat → Nat}
    (g : Bank n N L S safe s d b) (ht : t < N) :
    Valid N L (wire (s t)) :=
  segment_valid g.bounds ht (by omega) (g.bounds t ht).2.1

theorem Bank.not_start {b : Map} {L : Nat} {s d : Nat → Nat}
    (g : Bank n N L S safe s d b) (ht : t < N) {j : Nat} (hj : j < t) :
    b (pos s d (t+1) (slot j)) ≠ b (wire (s t)) := by
  intro eq
  have v := pos_valid g.bounds (x:=slot j) (show j < N by omega) ht
  have same := g.inj _ _ v (g.from_slot ht) eq
  rw [← inserted s d t] at same
  have ne := pos_inj (g.bounds.ord (t+1) ht) _ _ same
  have := Spot.slot.inj ne
  omega

theorem across_unchanged {b c : Map} {L M : Nat} {s d s' d' : Nat → Nat}
    (g : Bank n N L S safe s d b) (_other : Bank n N M S safe s' d' c)
    (split : Apart b c N L M) (clock : t+a+1=N)
    (act : Transfer N M safe s' d' c t A B) {j : Nat} (hj : j < a+1) :
    B (b (pos s d (a+1) (slot j))) = A (b (pos s d (a+1) (slot j))) := by
  have v := pos_valid g.bounds (x:=slot j) (show j < N by omega) (show a+1 ≤ N by omega)
  have p := only_past (g.bounds.ord (a+1) (by omega)) (x:=slot j) hj
  exact act.2 _ (g.clean _ v) (split.far clock v p)

theorem other_start {b c : Map} {L M : Nat} {s d s' d' : Nat → Nat}
    (g : Bank n N L S safe s d b) (other : Bank n N M S safe s' d' c)
    (split : Apart b c N L M) (clock : t+a+1=N) {j : Nat} (hj : j < a+1) :
    b (pos s d (a+1) (slot j)) ≠ c (wire (s' t)) := by
  have v := pos_valid g.bounds (x:=slot j) (show j < N by omega) (show a+1 ≤ N by omega)
  intro eq
  obtain ⟨_,_,_,bad,_⟩ := split _ _ v (other.from_slot (by omega)) eq
  contradiction

-- 两组不变量都只跟踪真实货物。输入库存不需额外假设。
structure Cargo (sh dh sv dv : Nat → Nat) (h v : Map)
    (goods : Nat → Cell) (a t : Nat) (A : Board) : Prop where
  waiting : ∀ j, j < a → A (h (pos sh dh a (slot j))) = goods (t+a-1-j)
  shipped : ∀ j, j < t → A (v (pos sv dv t (slot j))) = goods j

variable {goods : Nat → Cell}

theorem cargo_step (g : Dual n N H V S safe sh dh sv dv h v blank)
    (clock : t+a+1=N) (old : Cargo sh dh sv dv h v goods (a+1) t A)
    (forward : Transfer N V safe sv dv v t A B)
    (backward : Transfer N H safe sh dh h a D
      (swap (v (wire (sv t))) (h (wire (sh a))) B)) :
    Cargo sh dh sv dv h v goods a (t+1) D := by
  have parts : Apart h v N H V := g.common
  have clock' : a+t+1=N := by omega
  have hmove := fun {j} => across_unchanged g.horiz g.vert parts clock forward (j:=j)
  have vmove := fun {j} => across_unchanged g.vert g.horiz parts.flip clock' backward (j:=j)
  constructor
  · intro j hj
    rw [← backward.1 (slot j) (by change j < N; omega)]
    rw [sw_fixed _ (other_start g.horiz g.vert parts clock (by omega : j < a+1))
      (g.horiz.not_start (by omega) hj)]
    rw [hmove (j:=j) (by omega),old.waiting j (by omega)]
    congr 1
    omega
  · intro j hj
    rw [← vmove hj]
    by_cases eq : j = t
    · subst j
      have got := (hmove (j:=a) (by omega)).trans (old.waiting a (by omega))
      rw [inserted] at got
      rw [inserted,sw_self,got]
      congr 1
      omega
    rw [sw_fixed _ (g.vert.not_start (by omega) (by omega : j < t))
      (other_start g.vert g.horiz parts.flip clock' hj)]
    rw [forward.1 (slot j) (by change j < N; omega),old.shipped j (by omega)]

noncomputable def eventCost (K S N : Nat) (sh dh sv dv : Nat → Nat) (h v : Map)
    (t : Nat) := bankPrice K S sv dv v t + 1 + bankPrice K S sh dh h (N-1-t)

theorem actual_event (g : Dual n N H V S safe sh dh sv dv h v blank)
    (jumps : BlankJump K) (pair : DoubleSwap K)
    (clock : t+a+1=N) (old : Cargo sh dh sv dv h v goods (a+1) t A) :
    ∃ D, Run n A D (blank t) (blank (t+1)) (eventCost K S N sh dh sv dv h v t) ∧
      Cargo sh dh sv dv h v goods a (t+1) D := by
  obtain ⟨B,r1,fwd⟩ := g.vert.forward (by omega : t < N) jumps pair A
  have r2 := Run.single B (g.vert.inside _ (g.vert.from_slot (by omega : t < N)))
    (g.horiz.inside _ (g.horiz.from_slot (by omega : a < N))) (g.turn t a clock)
  obtain ⟨D,r3,bwd⟩ := g.horiz.backward (by omega : a < N) jumps pair
    (swap (v (wire (sv t))) (h (wire (sh a))) B)
  refine ⟨D,?_,cargo_step g clock old fwd bwd⟩
  rw [g.start t (by omega),g.stop t a clock,eventCost,show N-1-t=a from by omega]
  exact (r1.trans r2).trans r3

theorem pipeline (g : Dual n N H V S safe sh dh sv dv h v blank)
    (jumps : BlankJump K) (pair : DoubleSwap K) (s0 : inside n (blank 0))
    (start : ∀ j, j < N → A (h (pos sh dh N (slot j))) = goods (N-1-j)) :
    ∃ D, Run n A D (blank 0) (blank N) (total N (eventCost K S N sh dh sv dv h v)) ∧
      ∀ j, j < N → D (v (pos sv dv N (slot j))) = goods j := by
  have ind : ∀ t, t ≤ N → ∃ D, Run n A D (blank 0) (blank t)
      (total t (eventCost K S N sh dh sv dv h v)) ∧
      Cargo sh dh sv dv h v goods (N-t) t D := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨A,.stop s0,?_,?_⟩
      · simpa using start
      · intro j hj; omega
    | succ t ih =>
      intro ht
      obtain ⟨B,r,hb⟩ := ih (by omega)
      rw [show N-t = N-(t+1)+1 by omega] at hb
      obtain ⟨D,step,ok⟩ := actual_event g jumps pair
        (show t+(N-(t+1))+1 = N from by omega) hb
      exact ⟨D,r.trans step,ok⟩
  obtain ⟨D,r,done⟩ := ind N (by omega)
  exact ⟨D,r,done.shipped⟩

-- 预排与输出绝无位置冲突。这一步从实际演练的单射性推出。
theorem Bank.homes {L : Nat} {s d : Nat → Nat} {b : Map}
    (g : Bank n N L S safe s d b) {i j : Nat} (hi : i < N) (hj : j < N)
    (eq : b (pos s d N (slot i)) = b (pos s d N (slot j))) : i = j := by
  have vi := pos_valid g.bounds (x:=slot i) hi (Nat.le_refl N)
  have vj := pos_valid g.bounds (x:=slot j) hj (Nat.le_refl N)
  exact Spot.slot.inj (pos_inj (g.bounds.ord N (by omega)) _ _ (g.inj _ _ vi vj eq))

#print axioms pipeline
#print axioms Bank.homes
end SlideNet
