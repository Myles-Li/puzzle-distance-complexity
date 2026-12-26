-- 用静态的格位表估计终态调整量。异常槽按终态单射只计一次。
import sparse.RatedCuts
namespace RatedLine
open SlideCore SharedLine.Spot TimedDrain
open SharedLine (Spot coord Barrier Banded total total_mono total_mul total_add total_change
  one_sparse transpose one_cell zero_total)
variable {s : Spec} {d stamp : Dest} {N L t m : Nat}
  {S : Rated.Rate} {cheap W stock : Nat} {recent exc : Dest}

def slotTax (tax : Dest) : Spot → Nat
  | slot q => tax q
  | wire _ => 0

theorem slotTax_sum (h : Intervals s d N L) (tax : Dest) :
    total N (fun j => slotTax tax (pos s d N (slot j))) ≤ total N tax := by
  let hit := fun j q => if pos s d N (slot j) = slot q then 1 else 0
  let score := fun j q => tax q * hit j q
  have row (j : Nat) (hj : j<N) :
      slotTax tax (pos s d N (slot j)) ≤ total N (score j) := by
    cases e : pos s d N (slot j) with
    | wire _ => exact Nat.zero_le _
    | slot q =>
      have p := Rated.pos_valid h (x:=slot j) hj (Nat.le_refl _)
      rw [e] at p
      have k := Freight.value_below (F:=score j) q (show q<N from p)
      rw [show score j q=tax q by simp [score,hit,e]] at k
      exact k
  have u := total_mono N row
  rw [transpose] at u
  refine Nat.le_trans u ?_
  apply total_mono
  intro q _
  have k : total N (fun j => hit j q) ≤ 1 := by
    apply one_sparse
    · intro i _;dsimp only [hit];split <;> omega
    intro i j _ _ hi hj
    dsimp only [hit] at hi hj
    split at hi
    · rename_i ei
      split at hj
      · rename_i ej
        exact Spot.slot.inj (pos_inj (h.ord _ (Nat.le_refl _)) _ _ (ei.trans ej.symm))
      · omega
    · omega
  dsimp only [score]
  rw [total_mul]
  exact Nat.le_trans (Nat.mul_le_mul_left (tax q) k) (by rw [Nat.mul_one];omega)

def Compatible (s : Spec) (d : Dest) (N L j : Nat) (x : Spot) :=
  Rated.Valid N L x ∧ s j ≤ coord d x ∧
  ∀ c, Barrier s d N c → s j ≤ c → coord d x ≤ c

theorem placed (h : Intervals s d N L) {j : Nat} (hj : j<N) :
    Compatible s d N L j (pos s d N (slot j)) :=
  ⟨Rated.pos_valid h hj (Nat.le_refl _),no_retreat h (Nat.le_refl _) hj,
    fun _ sep left => no_cross h sep (Nat.le_refl _) hj left⟩

def offset (d : Dest) (j : Nat) (x : Spot) :=
  (d j - coord d x) + (coord d x - d j)

-- 网格和时刻表都是输入的静态数据。检验无需计算中途实槽位置。
structure Plan (s : Spec) (d : Dest) (S : Rated.Rate) (N L : Nat)
    (home : Rated.Map) (ref : Nat → Cell) where
  recent : Dest
  exc : Dest
  cheap : Nat
  W : Nat
  stock : Nat
  periods : Nat
  stamp : Dest
  width : Nat
  base : Dest
  tax : Dest
  across : Nat
  phased : Phased s d S recent exc stamp N L cheap W stock N periods
  bands : Banded s d N L width
  costs : ∀ j, j<N → ∀ x, Compatible s d N L j x →
    dist (ref j) (home x) ≤ base j + slotTax tax x + 2*offset d j x +
      across*otherTime stamp j x

variable {home : Rated.Map} {ref : Nat → Cell}

def Plan.book (p : Plan s d S N L home ref) (h : Intervals s d N L) :=
  ledger_of_dates h p.phased.dates

def Plan.endFee (p : Plan s d S N L home ref) :=
  total N p.base + total N p.tax + 4*(L*p.width) + p.across*(p.periods*(2*(L+p.periods*p.stock)))

theorem terminal_fee (p : Plan s d S N L home ref) (h : Intervals s d N L) :
    ExactShift.cost N ref (fun j => home (pos s d N (slot j))) ≤ p.endFee := by
  have work := total_mono N (fun j hj => p.costs _ hj _ (placed h hj))
  rw [total_add,total_add,total_add,total_mul,total_mul] at work
  have t := slotTax_sum h p.tax
  have a := Nat.mul_le_mul_left p.across (misplaced_total h p.phased)
  have u : total N (fun j => offset d j (pos s d N (slot j))) ≤ 2*(L*p.width) :=
    banded_error h p.bands
  unfold misplaced at a
  refine Nat.le_trans work ?_
  change total N p.base + _ + _ + _ ≤ _
  unfold Plan.endFee
  omega

#print axioms terminal_fee
end RatedLine
