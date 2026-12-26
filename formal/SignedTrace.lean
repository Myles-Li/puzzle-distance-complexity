-- SPDX-License-Identifier: MIT
-- 半径二的锁定。支集与分离控制水平净位移，列重上界三控制没有锁定的列。
import UncertainSigned
import UncertainInterface

namespace LoopLock.Ternary
open Step
set_option maxHeartbeats 900000

-- 仅依赖行间隔的结论可共用原来的布局引理。
theorem plain {n t : Int} {rows cols : List Int} {x : Int → Int → Int}
    (lay : Signed n t rows cols x) : Layout n t rows cols (fun _ _ => 0) :=
  ⟨lay.positive,lay.canonical,fun _ _ _ => Or.inl rfl,fun _ _ _ _ => rfl,lay.sep⟩

theorem near_fixed {n t : Int} {rows cols : List Int} {x : Int → Int → Int} {w : Word}
    (hn : 2*t < n) (lay : Signed n t rows cols x) (done : Realizes n rows x w)
    {r : Int} (hr : r ∈ rows) :
    ∀ c e : Int, -t ≤ e → e ≤ t → e ≠ x r c →
      same n (run n (r-e,c) w) (r-e,c) := by
  intro c e hl hu hne
  apply done.fixed
  intro s hs he
  have ht := lay.positive
  have hbit := lay.bits s hs c
  by_cases h : r = s
  · subst s
    have eq := mod_small he (by omega) (by omega)
    omega
  · have y := add_congr he (x s c)
    rw [show r-e+x s c = r+(x s c-e) by omega, show s-x s c+x s c = s by omega] at y
    exact lay.sep r s hr hs h _ (by omega) (by omega) y

theorem realize_plan {n t : Int} {rows cols : List Int} {x : Int → Int → Int} {w : Word}
    (lay : Signed n t rows cols x) (h : Plan n x (fun _ => 0) rows w) :
    Realizes n rows x w := by
  constructor
  · intro r hr c
    have e := plan_ring (c:=c) h (signed_separates lay) hr
    simp only [frame, Int.add_zero] at e
    rw [e]
    exact ⟨rfl,rfl⟩
  · intro p c outside
    have e := plan_fixed h outside
    simp only [frame, Int.add_zero] at e
    rw [e]
    exact ⟨rfl,rfl⟩

theorem many_horizontal {n t : Int} {rows cols : List Int}
    {x : Int → Int → Int} {w : Word}
    (hn : 2 ≤ n) (lay : Signed n t rows cols x) (diff : distinct rows)
    (done : Realizes n rows x w) : rows.length ≤ hori w := by
  rw [← blocker_count n 0 0 w]
  apply packing (R:=fun r i => (r-x r 0)%n = i%n) diff
  · intro r hr
    apply Classical.byContradiction
    intro h
    exact ring_blocked (c:=0) hn done hr (fun i hi he => h ⟨i,hi,he⟩)
  · intro r s hr hs i er es
    apply Classical.byContradiction
    intro hne
    exact signed_separates lay r s hr hs hne 0 (er.trans es.symm)

theorem tight_rows {n t : Int} {rows cols : List Int} {x : Int → Int → Int} {w : Word}
    (short : (w.length : Int)+1 < n)
    (size : cols.length ≤ rows.length)
    (lay : Signed n t rows cols x) (diff : distinct rows)
    (done : Realizes n rows x w) :
    ∀ r, 0 ≤ r → r < n → vx n r w = if r ∈ rows then 1 else 0 := by
  have hc := many_horizontal (by omega) lay diff done
  have sums := count_moves w
  have few : (vert w : Int)+cols.length < n := by omega
  intro r hr hu
  by_cases hm : r ∈ rows
  · rw [if_pos hm]
    apply tight_horizontal (exc:=cols) (by simpa using short) few
    intro c _ _ hc
    have e := (done.ring r hm c).2
    rw [lay.support r hm c hc, Int.sub_zero] at e
    exact e
  · rw [if_neg hm]
    apply tight_horizontal (exc:=cols) (by simp; omega) few
    intro c _ _ hc
    have hf : ∀ s, s ∈ rows → r%n ≠ (s-x s c)%n := by
      intro s hs e
      rw [lay.support s hs c hc, Int.sub_zero] at e
      have z := canonical_eq ⟨hr,hu⟩ (lay.canonical s hs) e
      exact hm (z.symm ▸ hs)
    simpa using (done.fixed r c hf).2

theorem read_at {n c t : Int} {w : Word} {rows cols chosen : List Int}
    {x : Int → Int → Int}
    (hn : 2*t < n) (lay : Signed n t rows cols x)
    (valid : validRows n w) (done : Realizes n rows x w)
    (net : ∀ i, 0 ≤ i → i < n → vx n i w = if i ∈ rows then 1 else 0)
    (zero : ∀ j, vy n j w = 0)
    (picked : ∀ r, r ∈ chosen → r ∈ rows ∧ clean n r t w)
    (cheap : cost n c w ≤ 2*t+1) :
    Reads n c (fun r => x r c) chosen 0 w := by
  intro a r b he h
  subst w
  have good := picked r h
  have q := clear_side (plain lay) good.1 valid net good.2
  have pos := lay.positive
  rw [Int.zero_add]
  exact lock_vector (by omega) q.1 q.2 zero (near_fixed hn lay done good.1) c cheap

structure Selection (n t : Int) (rows : List Int) (x : Int → Int → Int)
    (w : Word) (chosen extra bad : List Int) : Prop where
  picked : ∀ r, r ∈ chosen → r ∈ rows ∧ clean n r t w
  sparse : ∀ c, 0 ≤ c → c<n → mass (fun r => x r c) chosen ≤ 3
  dirty : ∀ r, r ∈ bad → ¬clean n r t w
  subset : ∀ r, r ∈ bad → r ∈ rows
  diff : distinct bad
  weight : total n.toNat (fun c => mass (fun r => x r c) extra) ≤ (bad.length : Int)

theorem trip_sparse {x : Int → Int} {rs : List Int}
    (few : mass x rs ≤ 3) : trip x 0 rs ≤ 6 := by
  have e := trip_append x 0 [] rs
  simp [trip,norm] at e
  omega

theorem charge_trace {n t : Int} {w : Word} {rows cols chosen bad : List Int}
    {x : Int → Int → Int}
    (ht : 2≤t) (hn : 2*t < n) (short : (w.length : Int)+1 < n)
    (size : cols.length ≤ rows.length)
    (lay : Signed n t rows cols x) (diff : distinct rows)
    (valid : validRows n w) (done : Realizes n rows x w)
    (sel : Selection n t rows x w chosen [] bad) :
    distinct (scan chosen w) ∧ (∀ r, r ∈ scan chosen w ↔ r ∈ chosen) ∧
    (rows.length : Int) + 2*(bad.length : Int) + tour n x (scan chosen w) ≤ (w.length : Int) := by
  have natn := Int.toNat_of_nonneg (show 0 ≤ n by omega)
  have net := tight_rows short size lay diff done
  have zero := tight_cols (by omega) (by omega) done
  have once : ∀ r, r ∈ chosen → occ r true w = 1 := by
    intro r hr
    have e := sel.picked r hr
    exact occurs_once (plain lay) valid net e.1 e.2
  have nodup := scan_distinct (chosen:=chosen) (w:=w)
    (fun r hr => by rw [once r hr]; omega)
  have scan_iff : ∀ r, r ∈ scan chosen w ↔ r ∈ chosen := by
    intro r
    constructor
    · exact fun h => (scan_mem.mp h).1
    · intro hr
      exact scan_mem.mpr ⟨hr,occ_positive.mp (by rw [once r hr]; omega)⟩
  refine ⟨nodup,scan_iff,?_⟩
  have perCol : ∀ c, 0 ≤ c → c<n →
      trip (fun r => x r c) 0 (scan chosen w) ≤ cost n c w := by
    intro c hl hu
    by_cases cheap : cost n c w ≤ 2*t+1
    · have rd := read_at hn lay valid done net zero sel.picked cheap
      exact trip_cheap rd (by rw [zero,Int.add_zero])
    · have le := mass_subset (fun r => x r c) nodup (fun r hr => (scan_iff r).mp hr)
      have l := sel.sparse c hl hu
      have u := trip_sparse (Int.le_trans le l)
      omega
  have v := total_le (k:=n.toNat) (fun c g l => perCol c g (by omega))
  rw [total_cost (by omega)] at v
  have a := dirty_le (plain lay) sel.diff sel.subset sel.dirty
  have b := budget (by omega) diff lay.canonical valid net
  unfold tour; omega

#print axioms charge_trace
end LoopLock.Ternary

