-- 多根线展平成一条编号带。每个区间不越分隔切口，因而误差按单线宽度计算。
import sparse.LineAction
namespace SharedLine
open Spot

variable {s d : Nat → Nat} {N L t j i b W : Nat}

def Barrier (s d : Nat → Nat) (N b : Nat) : Prop :=
  ∀ q, q < N → s q ≤ b → d q ≤ b

def Banded (s d : Nat → Nat) (N L W : Nat) : Prop :=
  ∀ i, i < L → ∃ b, b ≤ i ∧ i-b ≤ W ∧ Barrier s d N b

theorem no_retreat (h : Intervals s d N L) (ht : t ≤ N) (hj : j < t) :
    s j ≤ atTime s d t j := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases eq : j = t
    · subst j; rw [newborn]; omega
    have prev := ih (by omega) (by omega)
    have grow := (real_step h).monotone t ht j (by omega)
    omega

theorem no_cross (h : Intervals s d N L) (hb : Barrier s d N b) (ht : t ≤ N)
    (hj : j < t) (sj : s j ≤ b) : atTime s d t j ≤ b := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases eq : j = t
    · subst j; rw [newborn]; exact sj
    have prev := ih (by omega) (by omega)
    rcases old_step (h.ord t (by omega)) (show j < t by omega) with same|⟨u,v,w,_⟩
    · omega
    have bd := hb t ht (by omega)
    omega

theorem barrier_empty (h : Intervals s d N L) (hb : Barrier s d N b) (ht : t ≤ N) :
    gap N d (atTime s d) t b ≤ 0 := by
  refine Nat.le_trans (m := total N (fun _ => 0)) ?_ (by rw [zero_total]; omega)
  apply total_mono
  intro q hq
  unfold late
  split
  · rename_i a
    have z := no_retreat h ht a.1
    have bd := hb q hq (by omega)
    omega
  · omega

theorem rise_bound (h : Intervals s d N L) (hi : i+1 < L) (u : Nat)
    (earlier : ∀ t, t ≤ N → gap N d (atTime s d) t i ≤ u) :
    ∀ t, t ≤ N → gap N d (atTime s d) t (i+1) ≤ u+1 := by
  have tr := step_trace (real_step h)
  let z := atTime s d
  intro t ht
  induction t with
  | zero => rw [empty_gap]; omega
  | succ t old =>
    have ht' : t < N := by omega
    have ho : gap N d z t (i+1) ≤ u+1 := old (by omega)
    change gap N d z (t+1) (i+1) ≤ u+1
    by_cases keep : gap N d z (t+1) (i+1) ≤ gap N d z t (i+1)
    · omega
    obtain ⟨q, arrival⟩ := tr.arrival t ht' (i+1) hi
    have point : ∀ j, j < N →
        late d z (t+1) (i+1) j ≤ late d z (t+1) i j + (if j = q then 1 else 0) := by
      intro j _
      unfold late
      split
      · rename_i a
        by_cases eq : z (t+1) j = i+1
        · rcases arrival j a.1 eq with he|⟨jt,place⟩
          · rw [if_pos he]; omega
          · exact False.elim (keep (tr.greedy t ht' (i+1) hi j jt place a.2.2))
        · rw [if_pos (show j < t+1 ∧ z (t+1) j ≤ i ∧ i < d j from by omega)]
          omega
      · omega
    have agg := total_mono N (f := late d z (t+1) (i+1))
      (g := fun j => late d z (t+1) i j + (if j = q then 1 else 0)) point
    rw [total_add, one_cell] at agg
    have p : gap N d z (t+1) i ≤ u := earlier (t+1) ht
    change gap N d z (t+1) (i+1) ≤ gap N d z (t+1) i + (if q < N then 1 else 0) at agg
    split at agg <;> omega

theorem gap_above_barrier (h : Intervals s d N L) (hb : Barrier s d N b)
    (bi : b ≤ i) (hi : i < L) : ∀ t, t ≤ N → gap N d (atTime s d) t i ≤ i-b := by
  induction i with
  | zero =>
    have e : b = 0 := by omega
    subst b
    exact fun _ ht => barrier_empty h hb ht
  | succ i ih =>
    by_cases eq : b = i+1
    · subst b
      intro t ht
      exact Nat.le_trans (barrier_empty h hb ht) (by omega)
    have pred := ih (by omega) (by omega)
    rw [show i+1-b=i-b+1 from by omega]
    exact rise_bound h hi (i-b) pred

theorem total_const (n w : Nat) : total n (fun _ => w) = n*w := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,Nat.succ_mul]

noncomputable def error (s d : Nat → Nat) (N : Nat) := total N
  (fun j => (d j - atTime s d N j) + (atTime s d N j - d j))

theorem banded_error (h : Intervals s d N L) (hL : Banded s d N L W) :
    error s d N ≤ 2*(L*W) := by
  let z := atTime s d
  have cuts : total N (fun j => d j - z N j) ≤ L*W := by
    have point : ∀ j, j < N → d j - z N j ≤ total L (fun i => late d z N i j) := by
      intro j hj
      simp only [late, hj, true_and, cuts_count, Nat.min_eq_right (h j hj).2.2]
      omega
    have agg := total_mono N (f := fun j => d j - z N j)
      (g := fun j => total L (fun i => late d z N i j)) point
    rw [transpose N L (fun j i => late d z N i j)] at agg
    refine Nat.le_trans agg (Nat.le_trans (m := total L (fun _ => W)) ?_ ?_)
    · apply total_mono
      intro i hi
      obtain ⟨b,bi,near,hb⟩ := hL i hi
      exact Nat.le_trans (gap_above_barrier h hb bi hi N (by omega)) near
    · rw [total_const]; omega
  have balance := total_mono N (f := fun j => (z N j - d j) + d j)
    (g := fun j => (d j - z N j) + z N j) (fun j _ => by dsimp; omega)
  rw [total_add, total_add] at balance
  change total N (fun j => z N j - d j) + total N d ≤
    total N (fun j => d j - z N j) + total N (z N) at balance
  have b : total N (z N) ≤ total N d := (step_trace (real_step h)).budget
  change total N (fun j => (d j - z N j) + (z N j - d j)) ≤ 2*(L*W)
  rw [total_add]
  omega

-- 连续分成等宽小段时，区间两端在同一小段就足够。
theorem regular_bands (hn : 0 < W)
    (same : ∀ j, j < N → ∃ k, k*W < s j ∧ d j ≤ (k+1)*W) : Banded s d N L W := by
  intro i _hi
  have qr := Nat.mod_add_div i W
  have r := Nat.mod_lt i hn
  rw [Nat.mul_comm W] at qr
  refine ⟨(i/W)*W,by omega,by omega, ?_⟩
  intro j hj sj
  obtain ⟨k,lo,up⟩ := same j hj
  have le : k+1 ≤ i/W := by
    by_cases h : i/W ≤ k
    · have bad := Nat.mul_le_mul_right W h
      omega
    omega
  exact Nat.le_trans up (Nat.mul_le_mul_right W le)

#print axioms banded_error
#print axioms regular_bands
end SharedLine

