-- 每个核心格访问表唯一确定双向线表。横线反向编号，竖线正向编号。
import sparse.GridCost
namespace SharedGrid
open SlideCore SharedLine SharedLine.Spot SlideNet

abbrev Path := Nat → Cell
def bankMap (w f : Path) : Map
  | wire i => w i
  | slot q => f q

def reverseOrd (N : Nat) (f : Path) : Path := fun a => f (N-a)
def H0 (k N : Nat) (f : Path) := fun a => hs k (f (N-a)) (f (N-a-1))
def H1 (k N : Nat) (f : Path) := fun a => hd k (f (N-a)) (f (N-a-1))
def V0 (k : Nat) (f : Path) := fun t => vs k (f (t+1)) (f t)
def V1 (k : Nat) (f : Path) := fun t => vd k (f (t+1)) (f t)
def HM (k N : Nat) (f : Path) := bankMap (horizontal k) (reverseOrd N f)
def VM (k : Nat) (f : Path) := bankMap (vertical k) f

variable {n k N L t a i j : Nat} {f w : Path} {s d : Nat → Nat}

theorem inside_more {p : Cell} (h : inside (k*k) p) (hn : k*k ≤ n) : inside n p :=
  ⟨Nat.lt_of_lt_of_le h.1 hn,Nat.lt_of_lt_of_le h.2 hn⟩

theorem build_bank (hk : 13 ≤ k) (hn : k*k ≤ n)
    (cells : ∀ i, i ≤ L → inside (k*k) (w i))
    (ok : ∀ i, Safe k (w i))
    (outside : ∀ i, ¬ Core k (w i))
    (distinct : ∀ i j, 0 < i → 0 < j → w i = w j → i = j)
    (vis : Visits k N f) (ranges : Intervals s d N L)
    (terminal : ∀ t, t < N → box k (w (d t)) = box k (f t))
    (near : ∀ t i, t < N → s t ≤ i → i < d t → dist (w (i+1)) (w i) ≤ 2)
    (skip : ∀ t i, t < N → s t ≤ i → i < d t → dist (w (i+1)) (w i) ≠ 1 →
      Aux n (Safe k) (w (i+1)) (w i) 10) :
    Bank n N L (localSize k) (Safe k) s d (bankMap w f) := by
  have ci := fun i hi => inside_more (cells i hi) hn
  constructor
  · exact ranges
  · intro x hx
    cases x with
    | wire i => exact ci i hx.2
    | slot q => exact (vis.core q (Nat.le_of_lt hx)).valid hn
  · intro x hx
    cases x with
    | wire i => exact ok i
    | slot q => exact (vis.core q (Nat.le_of_lt hx)).safe
  · intro p q hp hq eq
    simp only [bankMap] at eq
    cases p with
    | wire i =>
      cases q with
      | wire j => exact congrArg wire (distinct i j hp.1 hq.1 eq)
      | slot j =>
        change w i = f j at eq
        exact False.elim (outside i (by rw [eq]; exact vis.core j (Nat.le_of_lt hq)))
    | slot i =>
      cases q with
      | wire j =>
        change f i = w j at eq
        exact False.elim (outside j (by rw [← eq]; exact vis.core i (Nat.le_of_lt hp)))
      | slot j =>
        exact congrArg slot
          (vis.distinct i j (Nat.le_of_lt hp) (Nat.le_of_lt hq) eq)
  · intro t ht
    exact box_aux hk hn (vis.core t (Nat.le_of_lt ht)) (ci (d t) (ranges t ht).2.2)
      (terminal t ht).symm
  · exact skip
  · intro t i q ht lo hi qt eq
    have bound := (ranges t ht).2.2
    exact box_aux3 hk hn (vis.core q (by omega)) (ci i (by omega))
      (ci (i+1) (by omega)) (by rw [←eq]; exact (terminal q (by omega)).symm)
      (near t i ht lo hi)

theorem Visits.rev (g : Visits k N f) : Visits k N (reverseOrd N f) := by
  constructor
  · exact fun t _ => g.core _ (Nat.sub_le _ _)
  · intro i j hi hj eq
    have a := g.distinct (N-i) (N-j) (by omega) (by omega) eq
    omega

theorem h_off (hk : 13 ≤ k) (i : Nat) : ¬ Core k (horizontal k i) :=
  fun valid => valid.not_row (station_stripe hk _)

theorem v_off (hk : 13 ≤ k) (i : Nat) : ¬ Core k (vertical k i) :=
  fun valid => valid.not_col (station_stripe hk _)

theorem Visits.hs (g : Visits k N f) (hk : 13 ≤ k) (ht : t < N) :
    Span k (side k) (H0 k N f t) (H1 k N f t) :=
  hspan hk (g.core (N-t) (by omega)) (g.core (N-t-1) (by omega))

theorem Visits.vs (g : Visits k N f) (hk : 13 ≤ k) (ht : t < N) :
    Span k (thin k) (V0 k f t) (V1 k f t) :=
  vspan hk (g.core (t+1) ht) (g.core t (by omega))

theorem Visits.hbank (g : Visits k N f) (hk : 13 ≤ k) (hn : k*k ≤ n) :
    Bank n N (hw k) (localSize k) (Safe k) (H0 k N f) (H1 k N f) (HM k N f) := by
  refine build_bank hk hn (fun _ hi => h_inside hk hi)
    (fun i => Or.inr (Or.inl (station_stripe hk _))) (h_off hk)
    (fun _ _ => h_inj hk) g.rev ?_ ?_ ?_ ?_
  · intro t ht
    have b := g.hs hk ht
    exact ⟨b.lo,b.order,b.hi⟩
  · intro t ht
    exact h_dest hk (g.core (N-t) (by omega)) (f (N-t-1))
  · intro t i ht lo hi
    have b := g.hs hk ht
    have step := hadj hk (Nat.lt_of_lt_of_le b.lo lo) (b.succ (sides hk).1 lo hi)
    omega
  · intro t i ht lo hi bad
    have b := g.hs hk ht
    exact False.elim (bad (hadj hk (Nat.lt_of_lt_of_le b.lo lo) (b.succ (sides hk).1 lo hi)))

theorem Visits.vbank (g : Visits k N f) (hk : 13 ≤ k) (hn : k*k ≤ n) :
    Bank n N (vw k) (localSize k) (Safe k) (V0 k f) (V1 k f) (VM k f) := by
  refine build_bank hk hn (fun _ hi => v_inside hk hi)
    (fun i => Or.inr (Or.inr (station_stripe hk _))) (v_off hk)
    (fun _ _ => v_inj hk) g ?_ ?_ ?_ ?_
  · intro t ht
    have b := g.vs hk ht
    exact ⟨b.lo,b.order,b.hi⟩
  · exact fun t ht => v_dest hk (f (t+1)) (g.core t (by omega))
  · intro t i ht lo hi
    have b := g.vs hk ht
    exact vnear hk (Nat.lt_of_lt_of_le b.lo lo) (b.succ (sides hk).2 lo hi)
  · intro t i ht lo hi bad
    have b := g.vs hk ht
    exact vaux hk hn (Nat.lt_of_lt_of_le b.lo lo) (Nat.le_trans hi b.hi)
      (b.succ (sides hk).2 lo hi) bad

theorem Visits.asDual (g : Visits k N f) (hk : 13 ≤ k) (hn : k*k ≤ n) :
    Dual n N (hw k) (vw k) (localSize k) (Safe k)
      (H0 k N f) (H1 k N f) (V0 k f) (V1 k f) (HM k N f) (VM k f) f := by
  refine ⟨g.hbank hk hn,g.vbank hk hn,?_,fun _ _ => rfl,?_,?_⟩
  · intro x y vx vy eq
    cases x with
    | wire i =>
      cases y with
      | wire j => exact False.elim (h_not_v hk i j eq)
      | slot j =>
        change horizontal k i = f j at eq
        exact False.elim (h_off hk i (by rw [eq]; exact g.core j (Nat.le_of_lt vy)))
    | slot i =>
      cases y with
      | wire j =>
        change f (N-i) = vertical k j at eq
        exact False.elim (v_off hk j (by rw [← eq];exact g.core _ (Nat.sub_le _ _)))
      | slot j =>
        have t := g.distinct (N-i) j (Nat.sub_le _ _) (Nat.le_of_lt vy) eq
        change i < N at vx
        exact ⟨i,j,rfl,rfl,by omega⟩
  · intro t a clock
    change f (t+1) = f (N-a)
    rw [show N-a=t+1 from by omega]
  · intro t a clock
    change dist (vertical k (SharedGrid.vs k (f (t+1)) (f t)))
      (horizontal k (SharedGrid.hs k (f (N-a)) (f (N-a-1)))) = 1
    rw [show N-a=t+1 from by omega,Nat.add_sub_cancel]
    exact turning hk (g.core _ (by omega)) (g.core _ (by omega))

#print axioms Visits.asDual
end SharedGrid

