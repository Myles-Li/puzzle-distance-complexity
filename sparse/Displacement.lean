-- 将终态演练的线误差转换为真实格距，包含落在旧槽的牌。
import sparse.GridBank
namespace SharedGrid
open SlideCore SharedLine SharedLine.Spot SlideNet
variable {k n N W L i j a b : Nat} {w f : Path} {s d : Nat → Nat}

noncomputable def scatter (w f : Path) (s d : Nat → Nat) (N : Nat) : Path :=
  fun t => bankMap w f (pos s d N (slot t))

theorem fixed_lane_barrier (hp : 0 < W) (g : ∀ t, t < N → Span k W (s t) (d t))
    (a : Nat) : Barrier s d N (a*W) := by
  intro t ht lo
  obtain ⟨l,r⟩ := (g t ht).bounds hp
  have h : lane W (s t)+1 ≤ a := by
    by_cases big : a ≤ lane W (s t)
    · have bad := Nat.mul_le_mul_right W big
      omega
    omega
  exact Nat.le_trans r (Nat.mul_le_mul_right W h)

theorem end_lane (hp : 0 < W) (bounds : Intervals s d N ((2*k)*W))
    (g : ∀ t, t < N → Span k W (s t) (d t)) (hj : j < N) :
    lane W (atTime s d N j) = lane W (d j) := by
  have v := g j hj
  have l := (v.bounds hp).1
  have low := no_retreat bounds (Nat.le_refl _) hj
  have r := no_cross bounds (fixed_lane_barrier hp g (lane W (s j)+1))
    (Nat.le_refl N) hj (Nat.le_trans v.order (v.bounds hp).2)
  have z := v.lo
  rw [← v.same]
  exact Nat.div_eq_of_lt_le (by omega : lane W (s j)*W ≤ atTime s d N j - 1)
    (by omega : atTime s d N j - 1 < (lane W (s j)+1)*W)

theorem place_near (hk : 13 ≤ k) (_vis : Visits k N f)
    (boxEnd : ∀ j, j < N → box k (w (d j)) = box k (f j))
    {x : Spot} (h : Valid N L x) :
    dist (bankMap w f x) (w (coord d x)) ≤ 2*k := by
  cases x with
  | wire i => simp [dist,bankMap,coord]
  | slot j => exact same_box_near hk (boxEnd j h).symm

theorem scatter_bound (hk : 13 ≤ k) (hn : W ≤ n) (hp : 0 < W) (count : N ≤ n*n)
    (vis : Visits k N f)
    (bank : Bank n N ((2*k)*W) (localSize k) (Safe k) s d (bankMap w f))
    (boxEnd : ∀ j, j < N → box k (w (d j)) = box k (f j))
    (spans : ∀ t, t < N → Span k W (s t) (d t))
    (metric : ∀ i j, 0 < i → 0 < j → lane W i = lane W j →
      dist (w i) (w j) ≤ norm i j + 2*k) :
    total N (fun j => dist (scatter w f s d N j) (f j)) ≤ 10*(n*n*k) := by
  have a : total N (fun j => dist (scatter w f s d N j) (f j)) ≤
      total N (fun j => (d j-atTime s d N j+(atTime s d N j-d j)) + 6*k) := by
    apply total_mono
    intro j hj
    let z := atTime s d N j
    let x := scatter w f s d N j
    have near : dist x (w z) ≤ 2*k := place_near hk vis boxEnd
      (pos_valid bank.bounds (x:=slot j) hj (Nat.le_refl _))
    have finish := same_box_near hk (boxEnd j hj)
    have prev : 0 < z := (real_step bank.bounds).positive N (by omega) j hj
    have next := (spans j hj).lo
    have ord := (spans j hj).order
    have md := metric z (d j) prev (by omega) (end_lane hp bank.bounds spans hj)
    have e := triangle x (w z) (f j)
    have b := triangle (w z) (w (d j)) (f j)
    change dist x (f j) ≤ d j-z+(z-d j) + 6*k
    unfold norm at md
    omega
  have bands : Banded s d N ((2*k)*W) W :=
    regular_bands hp (fun j hj => ⟨_,(spans j hj).bounds hp⟩)
  have h := banded_error bank.bounds bands
  rw [total_add,total_const] at a
  change total N (fun j => dist (scatter w f s d N j) (f j)) ≤
    error s d N + N*(6*k) at a
  have w2 := Nat.mul_le_mul_right k (Nat.mul_le_mul hn hn)
  have n2 := Nat.mul_le_mul_right k count
  have t : 2*((2*k*W)*W) = 4*(W*W*k) := by
    rw [Nat.mul_assoc 2 k W, Nat.mul_assoc 2 (k*W) W, Nat.mul_assoc k W W,
      Nat.mul_comm k (W*W), ← Nat.mul_assoc]
  rw [t] at h
  rw [Nat.mul_left_comm N 6] at a
  omega

theorem scatter_homes (vis : Visits k N f) (off : ∀ i, ¬ Core k (w i))
    (bank : Bank n N L (localSize k) (Safe k) s d (bankMap w f)) :
    Homes n k N (f N) (scatter w f s d N) := by
  have v := fun t ht => pos_valid bank.bounds (x:=slot t) ht (Nat.le_refl N)
  constructor
  · exact fun i hi => bank.inside _ (v i hi)
  · exact fun i hi => bank.clean _ (v i hi)
  · intro i hi eq
    have hv := v i hi
    unfold scatter at eq
    cases h : pos s d N (slot i) with
    | wire a =>
      rw [h] at eq
      change w a = f N at eq
      exact off a (by rw [eq];exact vis.core _ (Nat.le_refl N))
    | slot q =>
      rw [h] at hv eq
      change q < N at hv
      have same := vis.distinct q N (by omega) (by omega) eq
      omega
  · exact fun i j hi hj => bank.homes hi hj

noncomputable def Hscatter (k N : Nat) (f : Path) : Path :=
  scatter (horizontal k) (reverseOrd N f) (H0 k N f) (H1 k N f) N

noncomputable def pre (k N : Nat) (f : Path) : Path :=
  fun t => Hscatter k N f (N-1-t)

noncomputable def post (k N : Nat) (f : Path) : Path :=
  scatter (vertical k) f (V0 k f) (V1 k f) N

theorem pre_homes (hk : 13 ≤ k) (hn : k*k ≤ n) (g : Visits k N f) :
    Homes n k N (f 0) (pre k N f) := by
  have h : Homes n k N (f 0) (Hscatter k N f) := by
    have z := scatter_homes g.rev (h_off hk) (g.hbank hk hn)
    rw [show reverseOrd N f N = f 0 from by simp [reverseOrd]] at z
    exact z
  constructor
  · exact fun t ht => h.inside (N-1-t) (by omega)
  · exact fun t ht => h.safe (N-1-t) (by omega)
  · exact fun t ht => h.full (N-1-t) (by omega)
  · intro i j hi hj eq
    have ne := h.distinct (N-1-i) (N-1-j) (by omega) (by omega) eq
    omega

theorem post_homes (hk : 13 ≤ k) (hn : k*k ≤ n) (g : Visits k N f) :
    Homes n k N (f N) (post k N f) :=
  scatter_homes g (v_off hk) (g.vbank hk hn)

theorem pre_cost (hk : 13 ≤ k) (hn : k*k ≤ n) (count : N ≤ n*n) (g : Visits k N f) :
    total N (fun j => dist (pre k N f j) (f (j+1))) ≤ 10*(n*n*k) := by
  have e : total N (fun j => dist (Hscatter k N f j) (reverseOrd N f j)) ≤ 10*(n*n*k) := by
    apply scatter_bound hk (show side k ≤ n from hn) (sides hk).1 count g.rev (g.hbank hk hn)
    · exact fun j _ => h_dest hk (g.core (N-j) (by omega)) (f (N-j-1))
    · exact fun _ ht => g.hs hk ht
    · intro i j hi hj same
      rw [hmetric hk hi hj same]
      omega
  rw [← total_reverse] at e
  refine Nat.le_trans (m := total N (fun j => dist (Hscatter k N f (N-1-j))
    (reverseOrd N f (N-1-j)))) ?_ e
  apply total_mono
  intro j hj
  rw [pre,reverseOrd,show N-(N-1-j)=j+1 from by omega]
  omega

theorem post_cost (hk : 13 ≤ k) (hn : k*k ≤ n) (count : N ≤ n*n) (g : Visits k N f) :
    total N (fun j => dist (post k N f j) (f j)) ≤ 10*(n*n*k) := by
  apply scatter_bound hk (show thin k ≤ n from Nat.le_trans
    (Nat.mul_le_mul_left k (Nat.sub_le k 2)) hn) (sides hk).2 count g (g.vbank hk hn)
  · exact fun j ht => v_dest hk _ (g.core j (by omega))
  · exact fun _ ht => g.vs hk ht
  · exact fun _ _ hi hj eq => (vmetric hk hi hj eq).1

#print axioms pre_cost
#print axioms post_cost
end SharedGrid
