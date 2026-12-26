-- 把互不跨界的线展平后，每条线的库存和误差仍只按本线长度收费。
import sparse.RatedCalendar
namespace RatedLine
open TimedDrain
open SharedLine (Spot Position Pull Anchored coord swapSlots unswap same_coord
  rot unrot undo_rot redo_rot Injects finite_inj total total_mono total_add Step line_bound
  zero_total transpose one_cell swapSlots gap late empty_gap step_trace Barrier Banded
  total_const cuts_count)
open SharedLine.Spot
variable {s : Spec} {d : Dest} {N L t j i b W : Nat}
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


noncomputable def error (s : Spec) (d : Dest) (N : Nat) := total N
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



#print axioms banded_error
end RatedLine

namespace TimedDrain
open SharedLine
variable {N L lo hi a b c s r t x : Nat} {d : Dest} {z : Pos}

theorem count_le_gap (hx : x<b) (ht : hi≤t) :
    count N d z lo hi b t x ≤ gap N d z t (b-1) := by
  apply total_mono
  intro j _
  unfold here late marked
  split <;> split <;> omega

theorem estimate_tail (st : Step N L d z) (ha : 1 ≤ a) (_hb : b ≤ L)
    (hs : hi ≤ s) (hn : s+r ≤ N) (cap : gap N d z s (b-1) ≤ c)
    (initial : ∀ j, marked d lo hi b j → a ≤ z s j)
    (pr : Priority d z lo hi a b s r) :
    ∀ t, t ≤ r → ∀ x, a ≤ x → x < b →
      count N d z lo hi b (s+t) x ≤ (c+(x-a))-hits d z a b s t := by
  intro t
  induction t with
  | zero =>
    intro _ x _ xb
    have k := count_le_gap (N:=N) (d:=d) (z:=z) (lo:=lo) xb hs
    simp only [hits,total,Nat.add_zero,Nat.sub_zero]
    omega
  | succ t ih =>
    intro ht x ax xb
    have k := ih (by omega) x ax xb
    have p := keep (lo := lo) (x := x) (b := b) st
      (show hi ≤ s+t by omega) (by omega)
    have l : hits d z a b s (t+1) = hits d z a b s t + through d z a b (s+t) := rfl
    rw [Nat.add_succ,Nat.succ_eq_add_one (s+t),l]
    by_cases cov : through d z a b (s+t) = 1
    · rw [cov]
      by_cases active : ∃ j, marked d lo hi b j ∧ z (s+t) j = x
      · have q := pr (s+t) (by omega) (by omega) cov x ax xb active
        have := drop_at st (show hi ≤ s+t by omega) (by omega) q
        omega
      · have q := empty_at (N := N) (by omega) active
        by_cases eq : x=a
        · subst x
          have := no_left (t := t) st (by omega) hs ha initial
          omega
        · have := ih (by omega) (x-1) (by omega) (by omega)
          omega
    · have v : through d z a b (s+t) = 0 := by
        unfold through at cov ⊢
        split <;> split at cov <;> omega
      rw [v]
      omega

theorem clear_tail (st : Step N L d z) (ha : 1 ≤ a) (ab : a ≤ b) (hb : b ≤ L)
    (hs : hi ≤ s) (hn : s+r ≤ N) (cap : gap N d z s (b-1) ≤ c)
    (initial : ∀ j, marked d lo hi b j → a ≤ z s j)
    (pr : Priority d z lo hi a b s r)
    (supply : c+(b-a) ≤ hits d z a b s r) :
    ∀ j, marked d lo hi b j → b ≤ z (s+r) j := by
  by_cases h : a=b
  · subst b
    have q := no_left (t := r) st hn hs ha initial
    intro j mj
    by_cases ge : a ≤ z (s+r) j
    · exact ge
    have jn : j < N := by unfold marked at mj;omega
    have p := total_mono N (f := fun i => if i=j then 1 else 0)
      (g := here d z lo hi a (s+r) (a-1)) (fun i _ => by
        by_cases e : i=j
        · subst i; simp [here,mj,show z (s+r) j ≤ a-1 by omega]
        · simp [e])
    rw [one_cell,if_pos jn] at p
    unfold count at q
    omega
  have q := estimate_tail st ha hb hs hn cap initial pr r (by omega) (b-1) (by omega) (by omega)
  intro j mj
  by_cases ge : b ≤ z (s+r) j
  · exact ge
  have jn : j < N := by unfold marked at mj;omega
  have p := total_mono N (f := fun i => if i=j then 1 else 0)
    (g := here d z lo hi b (s+r) (b-1)) (fun i _ => by
      by_cases e : i=j
      · subst i; simp [here,mj,show z (s+r) j ≤ b-1 by omega]
      · simp [e])
  rw [one_cell,if_pos jn] at p
  unfold count at q
  omega



end TimedDrain

namespace RatedLine
open TimedDrain
open SharedLine (Spot total total_mono Barrier Banded)
variable {s : Spec} {d : Dest} {N L t j i b W : Nat}

theorem local_clean (h : Intervals s d N L) {lo hi l r a c : Nat} {u : Table}
    (hb : Barrier s d N c) (left : c<a) (ab : a≤b) (right : b≤L)
    (hs : hi ≤ l) (endW : l+r ≤ N) (w : Window s lo hi l r u)
    (initial : ∀ j, marked d lo hi b j → a ≤ atTime s d l j)
    (mem : ∀ x, a ≤ x → x < b → b ∈ u x)
    (supply : 2*(b-c) ≤ hits d (atTime s d) a b l r) :
    ∀ j, marked d lo hi b j → b ≤ atTime s d (l+r) j := by
  have limit := gap_above_barrier h hb (show c≤b-1 by omega) (by omega) l (by omega)
  exact clear_tail (real_step h) (by omega) ab right hs endW limit initial
    (priority_of_highest hs (best_window h endW w) mem) (by omega)

#print axioms local_clean
end RatedLine
