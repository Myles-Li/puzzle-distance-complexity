-- 共享运输的有限直线引理，Lean 4.8，仅依赖 Init。
import Init

namespace SharedLine

def total (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | m+1 => total m f + f m

theorem total_mono (n : Nat) {f g : Nat → Nat}
    (h : ∀ j, j < n → f j ≤ g j) : total n f ≤ total n g := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have old := ih (fun j hj => h j (by omega))
    have now := h n (by omega)
    rw [total, total]
    omega

theorem total_add (n : Nat) (f g : Nat → Nat) :
    total n (fun j => f j + g j) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total, ih]
    omega

theorem zero_total (n : Nat) : total n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [total, ih]

theorem transpose (n m : Nat) (f : Nat → Nat → Nat) :
    total n (fun j => total m (f j)) = total m (fun i => total n (fun j => f j i)) := by
  induction n with
  | zero => simp only [total, zero_total]
  | succ n ih =>
    simp only [total, ih, total_add]

theorem one_cell (n q : Nat) :
    total n (fun j => if j = q then 1 else 0) = if q < n then 1 else 0 := by
  induction n with
  | zero => rw [total, if_neg (by omega : ¬ q < 0)]
  | succ n ih =>
    rw [total, ih]
    split <;> split <;> split <;> omega

-- 线格从一开始编号，切口 i 在 i 与 i+1 之间。事件编号从零开始。
def late (d : Nat → Nat) (z : Nat → Nat → Nat) (t i j : Nat) : Nat :=
  if j < t ∧ z t j ≤ i ∧ i < d j then 1 else 0

def gap (N : Nat) (d : Nat → Nat) (z : Nat → Nat → Nat) (t i : Nat) : Nat :=
  total N (late d z t i)

-- 前提从单步操作读出。一格至多迎入一张新牌。若旧过境牌可用就必过边，
-- 此时缺口不增加。末项为真实牌总坐标不超过终点总坐标的行程预算。
structure Trace (N L : Nat) (d : Nat → Nat) (z : Nat → Nat → Nat) : Prop where
  positive : ∀ t, t ≤ N → ∀ j, j < t → 0 < z t j
  bounded : ∀ j, j < N → d j ≤ L
  arrival : ∀ t, t < N → ∀ i, i < L → ∃ q, ∀ j, j < t+1 → z (t+1) j = i →
    j = q ∨ (j < t ∧ z t j = i)
  greedy : ∀ t, t < N → ∀ i, i < L → ∀ j, j < t → z t j = i → i < d j →
    gap N d z (t+1) i ≤ gap N d z t i
  budget : total N (z N) ≤ total N d

variable {N L : Nat} {d : Nat → Nat} {z : Nat → Nat → Nat}

theorem empty_gap (N : Nat) (d : Nat → Nat) (z : Nat → Nat → Nat) (i : Nat) :
    gap N d z 0 i = 0 := by
  unfold gap
  have e : late d z 0 i = (fun _ => 0) := by
    funext j
    unfold late
    split <;> omega
  rw [e, zero_total]

theorem cut_bound (tr : Trace N L d z) (i : Nat) (hi : i < L) :
    ∀ t, t ≤ N → gap N d z t i ≤ i := by
  induction i with
  | zero =>
    intro t ht
    refine Nat.le_trans (m := total N (fun _ => 0)) ?_ ?_
    · apply total_mono
      intro j _hj
      unfold late
      split
      · rename_i h
        have p := tr.positive t ht j h.1
        omega
      · omega
    · rw [zero_total]; omega
  | succ i prev =>
    intro t ht
    induction t with
    | zero => rw [empty_gap]; omega
    | succ t old =>
      have ht' : t < N := by omega
      have ho := old (by omega)
      by_cases keep : gap N d z (t+1) (i+1) ≤ gap N d z t (i+1)
      · omega
      obtain ⟨q, arrival⟩ := tr.arrival t ht' (i+1) hi
      have point : ∀ j, j < N →
          late d z (t+1) (i+1) j ≤ late d z (t+1) i j + (if j = q then 1 else 0) := by
        intro j _hj
        unfold late
        split
        · rename_i h
          by_cases eq : z (t+1) j = i+1
          · rcases arrival j h.1 eq with he|⟨jt,place⟩
            · rw [if_pos he]; omega
            · exact False.elim (keep (tr.greedy t ht' (i+1) hi j jt place h.2.2))
          · rw [if_pos (show j < t+1 ∧ z (t+1) j ≤ i ∧ i < d j from by omega)]
            omega
        · omega
      have agg := total_mono N (f := late d z (t+1) (i+1))
        (g := fun j => late d z (t+1) i j + (if j = q then 1 else 0)) point
      rw [total_add, one_cell] at agg
      have p := prev (by omega) (t+1) ht
      change gap N d z (t+1) (i+1) ≤ gap N d z (t+1) i + (if q < N then 1 else 0) at agg
      split at agg <;> omega

theorem cuts_count (z d : Nat) (L : Nat) :
    total L (fun i => if z ≤ i ∧ i < d then 1 else 0) = min L d - z := by
  induction L with
  | zero => simp [total]
  | succ L ih =>
    rw [total, ih]
    split <;> omega

theorem triangular (L : Nat) :
    total L (fun i => i) + total L (fun i => i) + L = L * L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [total, Nat.succ_mul, Nat.mul_succ]
    omega

theorem displacement (tr : Trace N L d z) :
    total N (fun j => (d j - z N j) + (z N j - d j)) + L ≤ L * L := by
  have cuts : total N (fun j => d j - z N j) ≤ total L (fun i => i) := by
    have point : ∀ j, j < N → d j - z N j ≤ total L (fun i => late d z N i j) := by
      intro j hj
      simp only [late, hj, true_and, cuts_count, Nat.min_eq_right (tr.bounded j hj)]
      omega
    have agg := total_mono N (f := fun j => d j - z N j)
      (g := fun j => total L (fun i => late d z N i j)) point
    rw [transpose N L (fun j i => late d z N i j)] at agg
    exact Nat.le_trans agg (total_mono L (fun i hi => cut_bound tr i hi N (by omega)))
  have balance := total_mono N (f := fun j => (z N j - d j) + d j)
    (g := fun j => (d j - z N j) + z N j) (fun j _ => by dsimp; omega)
  rw [total_add, total_add] at balance
  change total N (fun j => z N j - d j) + total N d ≤
    total N (fun j => d j - z N j) + total N (z N) at balance
  have b := tr.budget
  have tri := triangular L
  rw [total_add]
  omega


-- 更直接的单步条件。旧牌坐标不退，区间经过切口且有过境牌时，
-- 必有一张旧过境牌越过该切口。单步总坐标只增加至多本次终点坐标。
structure Step (N L : Nat) (d : Nat → Nat) (z : Nat → Nat → Nat) : Prop where
  positive : ∀ t, t ≤ N → ∀ j, j < t → 0 < z t j
  bounded : ∀ j, j < N → d j ≤ L
  monotone : ∀ t, t < N → ∀ j, j < t → z t j ≤ z (t+1) j
  arrival : ∀ t, t < N → ∀ i, i < L → ∃ q, ∀ j, j < t+1 → z (t+1) j = i →
    j = q ∨ (j < t ∧ z t j = i)
  sent : ∀ t, t < N → ∀ i, i < L → z (t+1) t ≤ i → i < d t →
    ∀ j, j < t → z t j = i → i < d j →
    ∃ q, q < t ∧ z t q = i ∧ i < d q ∧ i < z (t+1) q
  localCost : ∀ t, t < N → total (t+1) (z (t+1)) ≤ total t (z t) + d t

theorem step_trace (s : Step N L d z) : Trace N L d z := by
  refine ⟨s.positive, s.bounded, s.arrival, ?_, ?_⟩
  · intro t ht i hi j hj old pos
    by_cases has : z (t+1) t ≤ i ∧ i < d t
    · obtain ⟨q, qlt, qold, qdest, qnew⟩ := s.sent t ht i hi has.1 has.2 j hj old pos
      have point : ∀ a, a < N →
          late d z (t+1) i a + (if a=q then 1 else 0) ≤
          late d z t i a + (if a=t then 1 else 0) := by
        intro a ha
        by_cases eq : a = q
        · subst a
          unfold late
          split <;> split <;> split <;> split <;> omega
        by_cases tt : a < t
        · have mo := s.monotone t ht a tt
          unfold late
          split <;> split <;> split <;> omega
        · unfold late
          split <;> split <;> split <;> omega
      have agg := total_mono N (f := fun a => late d z (t+1) i a + (if a=q then 1 else 0))
        (g := fun a => late d z t i a + (if a=t then 1 else 0)) point
      rw [total_add, total_add, one_cell, one_cell, if_pos (by omega : q < N), if_pos ht] at agg
      change gap N d z (t+1) i + 1 ≤ gap N d z t i + 1 at agg
      omega
    · apply total_mono
      intro a ha
      by_cases tt : a < t
      · have mo := s.monotone t ht a tt
        unfold late
        split <;> split <;> omega
      by_cases tt' : a = t
      · subst a
        unfold late
        split <;> split <;> omega
      · unfold late
        split <;> split <;> omega
  · suffices ∀ t, t ≤ N → total t (z t) ≤ total t d from this N (by omega)
    intro t
    induction t with
    | zero => intro; exact Nat.le_refl _
    | succ t ih =>
      intro ht
      have a := ih (by omega)
      have b := s.localCost t (by omega)
      change total (t+1) (z (t+1)) ≤ total t d + d t
      omega

theorem line_bound (s : Step N L d z) :
    total N (fun j => (d j - z N j) + (z N j - d j)) + L ≤ L * L :=
  displacement (step_trace s)

#print axioms line_bound
#print axioms cut_bound
#print axioms displacement
end SharedLine

