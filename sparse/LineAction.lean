-- 真实直线动作。每次新槽先放本次引入的新牌，执行旧槽换牌及区间轮换。
import sparse.SharedLine
namespace SharedLine

inductive Spot where
  | wire (i : Nat)
  | slot (q : Nat)
  deriving DecidableEq, Repr

open Spot
abbrev Position := Spot → Spot
abbrev Pull := Nat → Option Nat

def coord (d : Nat → Nat) : Spot → Nat
  | wire i => i
  | slot q => d q

-- 区间轮换：本次新牌 slot t → wire s → ⋯ → wire e → slot t。
def rot (t s e : Nat) : Position
  | wire i => if i = e then slot t else if s ≤ i ∧ i < e then wire (i+1) else wire i
  | slot q => if q = t then wire s else slot q

def unrot (t s e : Nat) : Position
  | wire i => if i = s then slot t else if s < i ∧ i ≤ e then wire (i-1) else wire i
  | slot q => if q = t then wire e else slot q

theorem undo_rot {s e : Nat} (h : s ≤ e) (t : Nat) (x : Spot) :
    unrot t s e (rot t s e x) = x := by
  cases x with
  | wire i =>
    by_cases eq : i = e
    · simp [rot, unrot, eq]
    by_cases hi : s ≤ i ∧ i < e
    · simp [rot, eq, hi, unrot, show i+1 ≠ s from by omega,
            show s < i+1 ∧ i+1 ≤ e from by omega]
    simp [rot, eq, hi, unrot, show i ≠ s from by omega,
          show ¬(s < i ∧ i ≤ e) from by omega]
  | slot q => by_cases eq : q = t <;> simp [rot, unrot, eq]

theorem redo_rot {s e : Nat} (h : s ≤ e) (t : Nat) (x : Spot) :
    rot t s e (unrot t s e x) = x := by
  cases x with
  | wire i =>
    by_cases eq : i = s
    · simp [unrot, rot, eq]
    by_cases hi : s < i ∧ i ≤ e
    · simp [unrot, eq, hi, rot, show i-1 ≠ e from by omega,
            show s ≤ i-1 ∧ i-1 < e from by omega, show i-1+1 = i from by omega]
    simp [unrot, eq, hi, rot, show i ≠ e from by omega,
          show ¬(s ≤ i ∧ i < e) from by omega]
  | slot q => by_cases eq : q = t <;> simp [rot, unrot, eq]

def swapSlots (d : Nat → Nat) (f : Pull) : Position
  | wire i => match f i with
      | none => wire i
      | some q => slot q
  | slot q => if f (d q) = some q then wire (d q) else slot q

def Anchored (d : Nat → Nat) (f : Pull) : Prop :=
  ∀ i q, f i = some q → d q = i

theorem unswap {d : Nat → Nat} {f : Pull} (h : Anchored d f) (p : Spot) :
    swapSlots d f (swapSlots d f p) = p := by
  cases p with
  | wire i =>
    cases eq : f i with
    | none => simp [swapSlots, eq]
    | some q => simp [swapSlots, eq, h i q eq]
  | slot q => by_cases eq : f (d q) = some q <;> simp [swapSlots, eq]

theorem same_coord {d : Nat → Nat} {f : Pull} (h : Anchored d f) (p : Spot) :
    coord d (swapSlots d f p) = coord d p := by
  cases p with
  | wire i =>
    cases eq : f i with
    | none => simp [swapSlots, coord, eq]
    | some q => simp [swapSlots, coord, eq, h i q eq]
  | slot q => by_cases eq : f (d q) = some q <;> simp [swapSlots, eq, coord]

def ready (d : Nat → Nat) (P : Position) (t : Nat) (p : Spot) : Prop :=
  ∃ j, j < t ∧ P (slot j) = p ∧ coord d p < d j

def eligible (s d : Nat → Nat) (P : Position) (t i q : Nat) : Prop :=
  s t ≤ i ∧ i < d t ∧ ¬ ready d P t (wire i) ∧
    q < t ∧ d q = i ∧ ready d P t (slot q)

-- 优先用线上的过境牌。确实需要旧槽时，可以任取一枚可用牌。
noncomputable def pick (s d : Nat → Nat) (P : Position) (t : Nat) : Pull :=
  fun i => by
    let _ := Classical.propDecidable (∃ q, eligible s d P t i q)
    exact if h : ∃ q, eligible s d P t i q then some h.choose else none

theorem chosen {s d : Nat → Nat} {P : Position} {t i q : Nat}
    (e : pick s d P t i = some q) : eligible s d P t i q := by
  let _ := Classical.propDecidable (∃ q, eligible s d P t i q)
  unfold pick at e
  split at e
  · rename_i h
    have eq := Option.some.inj e
    subst q
    exact h.choose_spec
  · contradiction

theorem skipped {s d : Nat → Nat} {P : Position} {t i : Nat}
    (e : pick s d P t i = none) : ∀ q, ¬ eligible s d P t i q := by
  let _ := Classical.propDecidable (∃ q, eligible s d P t i q)
  intro q h
  unfold pick at e
  split at e
  · contradiction
  · rename_i h'
    exact h' ⟨q,h⟩

theorem aligned (s d : Nat → Nat) (P : Position) (t : Nat) :
    Anchored d (pick s d P t) := fun _ _ e => (chosen e).2.2.2.2.1

noncomputable def pos (s d : Nat → Nat) : Nat → Position
  | 0 => id
  | t+1 => fun p => rot t (s t) (d t)
      (swapSlots d (pick s d (pos s d t) t) (pos s d t p))

noncomputable def plan (s d : Nat → Nat) (t : Nat) : Pull :=
  pick s d (pos s d t) t

noncomputable def staged (s d : Nat → Nat) (t : Nat) : Position :=
  fun p => swapSlots d (plan s d t) (pos s d t p)

noncomputable def atTime (s d : Nat → Nat) (t j : Nat) :=
  coord d (pos s d t (slot j))

theorem advance (s d : Nat → Nat) (t : Nat) (p : Spot) :
    pos s d (t+1) p = rot t (s t) (d t) (staged s d t p) := by
  rw [pos]
  rfl

variable {s d : Nat → Nat} {t j q i : Nat}

theorem future_stays (s d : Nat → Nat) (t q : Nat) (h : t ≤ q) :
    pos s d t (slot q) = slot q := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have no : plan s d t (d q) ≠ some q := by
      intro e
      have a := (chosen e).2.2.2.1
      omega
    rw [advance]
    simp [staged, ih (by omega), swapSlots, no, rot, show q ≠ t from by omega]

theorem staged_future (s d : Nat → Nat) (t q : Nat) (h : t ≤ q) :
    staged s d t (slot q) = slot q := by
  have no : plan s d t (d q) ≠ some q := by
    intro e
    have a := (chosen e).2.2.2.1
    omega
  simp [staged, future_stays s d t q h, swapSlots, no]

theorem inserted (s d : Nat → Nat) (t : Nat) :
    pos s d (t+1) (slot t) = wire (s t) := by
  rw [advance, staged_future s d t t (Nat.le_refl _)]
  simp [rot]

def Ordered (s d : Nat → Nat) (t : Nat) : Prop :=
  ∀ r, r < t → s r ≤ d r

def Injects (P : Position) : Prop := ∀ p q, P p = P q → p = q

theorem pos_inj (h : Ordered s d t) : Injects (pos s d t) := by
  induction t with
  | zero => intro p q hp; exact hp
  | succ t ih =>
    intro p q eq
    rw [advance, advance] at eq
    have e := congrArg (unrot t (s t) (d t)) eq
    simp only [undo_rot (h t (by omega))] at e
    have f := congrArg (swapSlots d (plan s d t)) e
    have align : Anchored d (plan s d t) := aligned s d _ _
    simp only [staged, unswap align] at f
    exact ih (fun r hr => h r (by omega)) p q f

theorem staged_inj (h : Ordered s d t) : Injects (staged s d t) := by
  intro p q eq
  have e := congrArg (swapSlots d (plan s d t)) eq
  have align : Anchored d (plan s d t) := aligned s d _ _
  simp only [staged, unswap align] at e
  exact pos_inj h p q e

theorem pos_onto (h : Ordered s d t) : ∀ p, ∃ q, pos s d t q = p := by
  induction t with
  | zero => intro p; exact ⟨p,rfl⟩
  | succ t ih =>
    intro p
    have a : Anchored d (plan s d t) := aligned s d _ _
    obtain ⟨q,e⟩ := ih (fun r hr => h r (by omega))
      (swapSlots d (plan s d t) (unrot t (s t) (d t) p))
    refine ⟨q,?_⟩
    rw [advance]
    simp only [staged, e, unswap a, redo_rot (h t (by omega))]

theorem stationary (s d : Nat → Nat) (t : Nat) (p : Spot) :
    coord d (staged s d t p) = coord d (pos s d t p) :=
  same_coord (aligned s d _ _) _

-- 逐牌的单步坐标变化。恰在待发送的线格上的旧牌向前一步。
theorem old_step (h : Ordered s d t) (hj : j < t) :
    atTime s d (t+1) j = atTime s d t j ∨
    (atTime s d (t+1) j = atTime s d t j + 1 ∧
     s t ≤ atTime s d t j ∧ atTime s d t j < d t ∧
     staged s d t (slot j) = wire (atTime s d t j)) := by
  unfold atTime
  rw [advance, ← stationary]
  cases e : staged s d t (slot j) with
  | wire i =>
    by_cases eq : i = d t
    · left; simp [rot, coord, eq]
    by_cases hi : s t ≤ i ∧ i < d t
    · right; simp [rot, coord, eq, hi, hi.1, hi.2]
    · left; simp [rot, coord, eq, hi]
  | slot q =>
    have ne : q ≠ t := by
      intro eq
      subst q
      have same := staged_inj h _ _ (e.trans (staged_future s d t t (by omega)).symm)
      have : j = t := Spot.slot.inj same
      omega
    left; simp [rot, ne]

theorem newborn (s d : Nat → Nat) (t : Nat) : atTime s d (t+1) t = s t := by
  simp [atTime, inserted, coord]

theorem arrival (h : Ordered s d t) (i : Nat) :
    ∃ q, ∀ j, j < t+1 → atTime s d (t+1) j = i →
      j = q ∨ (j < t ∧ atTime s d t j = i) := by
  by_cases eq : i = s t
  · refine ⟨t,?_⟩
    intro j hj landed
    by_cases jt : j = t
    · exact Or.inl jt
    rcases old_step h (show j < t by omega) with hold|⟨a,b,_⟩
    · right; omega
    omega
  have new : ∀ j, j < t+1 → atTime s d (t+1) j = i →
      staged s d t (slot j) = wire (i-1) ∨
      (j < t ∧ atTime s d t j = i) := by
    intro j hj landed
    have jt : j < t := by
      by_cases e : j = t
      · subst j; rw [newborn] at landed; omega
      omega
    rcases old_step h jt with hold|⟨a,_,_,p⟩
    · right; omega
    left; rw [p, show atTime s d t j = i-1 from by omega]
  by_cases got : ∃ q, staged s d t (slot q) = wire (i-1)
  · obtain ⟨q,e⟩ := got
    refine ⟨q,?_⟩
    intro j hj landed
    rcases new j hj landed with p|keep
    · left; exact Spot.slot.inj (staged_inj h _ _ (p.trans e.symm))
    · exact Or.inr keep
  refine ⟨0,?_⟩
  intro j hj landed
  rcases new j hj landed with p|keep
  · exact False.elim (got ⟨j,p⟩)
  · exact Or.inr keep

theorem load_ready (h : Ordered s d t) (left : s t ≤ i) (right : i < d t)
    (hj : j < t) (wherej : atTime s d t j = i) (wants : i < d j) :
    ∃ q, q < t ∧ staged s d t (slot q) = wire i ∧ i < d q := by
  cases e : plan s d t i with
  | some a =>
    obtain ⟨_,_,_,_,ha,⟨q,hq,rq,dest⟩⟩ := chosen e
    simp only [coord, ha] at dest
    exact ⟨q,hq,by simp [staged, rq, swapSlots,ha,e],dest⟩
  | none =>
    by_cases w : ready d (pos s d t) t (wire i)
    · obtain ⟨q,hq,pq,dest⟩ := w
      exact ⟨q,hq,by simp [staged,pq,swapSlots,e],dest⟩
    unfold atTime at wherej
    cases r : pos s d t (slot j) with
    | wire a =>
      simp only [r, coord] at wherej
      subst a
      exact False.elim (w ⟨j,hj,r,wants⟩)
    | slot a =>
      simp only [r, coord] at wherej
      have old : a < t := by
        by_cases lt : a < t
        · exact lt
        have same := pos_inj h _ _ (r.trans (future_stays s d t a (by omega)).symm)
        have : j = a := Spot.slot.inj same
        omega
      have rq : ready d (pos s d t) t (slot a) :=
        ⟨j,hj,r,by simp only [coord, wherej]; exact wants⟩
      exact False.elim (skipped e a ⟨left,right,w,old,wherej,rq⟩)

theorem serve (h : Ordered s d t) (left : s t ≤ i) (right : i < d t)
    (hj : j < t) (wherej : atTime s d t j = i) (wants : i < d j) :
    ∃ q, q < t ∧ atTime s d t q = i ∧ i < d q ∧ i < atTime s d (t+1) q := by
  obtain ⟨q,lt,placed,goal⟩ := load_ready h left right hj wherej wants
  refine ⟨q,lt,?_,goal,?_⟩
  · unfold atTime
    rw [← stationary, placed, coord]
  · unfold atTime
    rw [advance, placed]
    simp [rot, coord, show i ≠ d t from by omega, left, right]


theorem total_unit (n : Nat) : total n (fun _ => 1) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [total, ih]

theorem one_sparse (n : Nat) (f : Nat → Nat) (unit : ∀ j, j < n → f j ≤ 1)
    (unique : ∀ i j, i < n → j < n → 0 < f i → 0 < f j → i = j) :
    total n f ≤ 1 := by
  by_cases haveone : ∃ q, q < n ∧ 0 < f q
  · obtain ⟨q,qn,pq⟩ := haveone
    have b := one_cell n q
    rw [if_pos qn] at b
    refine Nat.le_trans (m := total n (fun j => if j = q then 1 else 0)) ?_ (by omega)
    apply total_mono
    intro j jn
    split
    · exact unit j jn
    · rename_i neq
      by_cases pos : 0 < f j
      · exact False.elim (neq (unique j q jn qn pos pq))
      omega
  refine Nat.le_trans (m := total n (fun _ => 0)) ?_ (by rw [zero_total]; omega)
  apply total_mono
  intro j jn
  by_cases pos : 0 < f j
  · exact False.elim (haveone ⟨j,jn,pos⟩)
  omega

theorem finite_inj (n m : Nat) (v f : Nat → Nat)
    (small : ∀ j, j < n → v j ≤ 1)
    (range : ∀ j, j < n → 0 < v j → f j < m)
    (inj : ∀ i j, i < n → j < n → 0 < v i → 0 < v j → f i = f j → i = j) :
    total n v ≤ m := by
  let z := fun j i => if 0 < v j ∧ i = f j then 1 else 0
  have a : total n v ≤ total n (fun j => total m (z j)) := by
    apply total_mono
    intro j jn
    by_cases pos : 0 < v j
    · simp only [z,pos,true_and,one_cell,if_pos (range j jn pos)]
      exact small j jn
    · omega
  rw [transpose n m z] at a
  refine Nat.le_trans a (Nat.le_trans (m := total m (fun _ => 1)) ?_ (by rw [total_unit]; omega))
  apply total_mono
  intro x _
  apply one_sparse
  · intro j _
    dsimp only [z]
    split <;> omega
  · intro i j hi hj pi pj
    dsimp only [z] at pi pj
    split at pi
    · rename_i a
      split at pj
      · rename_i b
        exact inj i j hi hj a.1 b.1 (a.2.symm.trans b.2)
      · omega
    · omega

theorem local_budget (h : Ordered s d (t+1)) :
    total (t+1) (atTime s d (t+1)) ≤ total t (atTime s d t) + d t := by
  have prev : Ordered s d t := fun r hr => h r (by omega)
  let z := atTime s d
  let v := fun j => z (t+1) j - z t j
  let f := fun j => z t j - s t
  have b : total t v ≤ d t - s t := by
    apply finite_inj t (d t - s t) v f
    · intro j hj
      have a := old_step prev hj
      dsimp only [v,z]
      omega
    · intro j hj pj
      have a := old_step prev hj
      dsimp only [v,z] at pj
      dsimp only [f,z]
      omega
    · intro i j hi hj pi pj eq
      have a := old_step prev hi
      have b := old_step prev hj
      dsimp only [v,z] at pi pj
      dsimp only [f,z] at eq
      rcases a with hold|⟨_,lo,_,wi⟩
      · omega
      rcases b with hold|⟨_,lo',_,wj⟩
      · omega
      rw [show atTime s d t i = atTime s d t j from by omega] at wi
      exact Spot.slot.inj (staged_inj prev _ _ (wi.trans wj.symm))
  have c : total t (z (t+1)) ≤ total t (fun j => z t j + v j) := by
    apply total_mono
    intro j _
    dsimp only [v]
    omega
  rw [total_add] at c
  change total t (atTime s d (t+1)) ≤ total t (atTime s d t) + total t v at c
  rw [total, newborn]
  have le := h t (by omega)
  omega


def Intervals (s d : Nat → Nat) (N L : Nat) : Prop :=
  ∀ j, j < N → 0 < s j ∧ s j ≤ d j ∧ d j ≤ L

variable {N L : Nat}

theorem Intervals.ord (h : Intervals s d N L) (t : Nat) (ht : t ≤ N) : Ordered s d t :=
  fun j hj => (h j (by omega)).2.1

theorem real_step (h : Intervals s d N L) : Step N L d (atTime s d) := by
  constructor
  · intro t
    induction t with
    | zero => intro _ j hj; omega
    | succ t ih =>
      intro ht j hj
      by_cases eq : j = t
      · subst j
        rw [newborn]
        exact (h t (by omega)).1
      have p := ih (by omega) j (by omega)
      have a := old_step (h.ord t (by omega)) (show j < t by omega)
      omega
  · exact fun j hj => (h j hj).2.2
  · intro t ht j hj
    have a := old_step (h.ord t (by omega)) hj
    omega
  · exact fun t ht i _ => arrival (h.ord t (by omega)) i
  · intro t ht i _ left right j hj atj wants
    rw [newborn] at left
    exact serve (h.ord t (by omega)) left right hj atj wants
  · exact fun t ht => local_budget (h.ord (t+1) ht)

theorem real_line_bound (h : Intervals s d N L) :
    total N (fun j => (d j - atTime s d N j) + (atTime s d N j - d j)) + L ≤ L * L :=
  line_bound (real_step h)

-- 从旧槽取走过境牌后，换回该槽的必是非过境牌，未来再不会使用此槽。
theorem cannot_reuse_now (h : Ordered s d (t+1)) (e : plan s d t i = some q) :
    ¬ ready d (pos s d (t+1)) (t+1) (slot q) := by
  obtain ⟨_,_,no,qt,dq,_⟩ := chosen e
  rintro ⟨j,hj,here,wants⟩
  have jt : j < t := by
    by_cases eq : j = t
    · subst j; rw [inserted] at here; contradiction
    omega
  rw [advance] at here
  have un := congrArg (unrot t (s t) (d t)) here
  rw [undo_rot (h t (by omega))] at un
  simp only [unrot,if_neg (show q ≠ t from by omega)] at un
  have prev := congrArg (swapSlots d (plan s d t)) un
  have a : Anchored d (plan s d t) := aligned s d _ _
  simp only [staged, unswap a] at prev
  simp only [swapSlots,dq,e] at prev
  exact no ⟨j,jt,prev,by simpa [coord,dq] using wants⟩

theorem remains_closed (h : Ordered s d (t+1)) (qt : q < t)
    (no : ¬ ready d (pos s d t) t (slot q)) :
    ¬ ready d (pos s d (t+1)) (t+1) (slot q) := by
  rintro ⟨j,hj,here,wants⟩
  have jt : j < t := by
    by_cases eq : j = t
    · subst j; rw [inserted] at here; contradiction
    omega
  have skip : plan s d t (d q) ≠ some q := fun e => no (chosen e).2.2.2.2.2
  rw [advance] at here
  have un := congrArg (unrot t (s t) (d t)) here
  rw [undo_rot (h t (by omega))] at un
  simp only [unrot,if_neg (show q ≠ t from by omega)] at un
  have prev := congrArg (swapSlots d (plan s d t)) un
  have a : Anchored d (plan s d t) := aligned s d _ _
  simp only [staged, unswap a] at prev
  simp only [swapSlots,if_neg skip] at prev
  exact no ⟨j,jt,prev,wants⟩


theorem slot_closed (h : Ordered s d N) (e : plan s d t i = some q)
    (after : t < N) : ¬ ready d (pos s d N) N (slot q) := by
  induction N with
  | zero => omega
  | succ m ih =>
    by_cases eq : m = t
    · subst m; exact cannot_reuse_now h e
    have qt := (chosen e).2.2.2.1
    exact remains_closed h (by omega) (ih (fun j hj => h j (by omega)) (by omega))

theorem unique_slot (h : Ordered s d N) {r : Nat} (ht : t < N) (hr : r < N)
    (et : plan s d t (d q) = some q) (er : plan s d r (d q) = some q) : t = r := by
  by_cases lt : t < r
  · exact False.elim (slot_closed (N := r) (fun j hj => h j (by omega)) et lt
      (chosen er).2.2.2.2.2)
  by_cases gt : r < t
  · exact False.elim (slot_closed (N := t) (fun j hj => h j (by omega)) er gt
      (chosen et).2.2.2.2.2)
  omega

noncomputable def pulls (s d : Nat → Nat) (N t : Nat) : Nat :=
  total N (fun q => if plan s d t (d q) = some q then 1 else 0)

theorem plan_budget (h : Ordered s d N) : total N (pulls s d N) ≤ N := by
  let f := fun t q => if plan s d t (d q) = some q then 1 else 0
  change total N (fun t => total N (f t)) ≤ N
  rw [transpose]
  refine Nat.le_trans (m := total N (fun _ => 1)) ?_ (by rw [total_unit]; omega)
  apply total_mono
  intro q _
  apply one_sparse
  · intro j _
    dsimp only [f]
    split <;> omega
  · intro i j hi hj pi pj
    dsimp only [f] at pi pj
    split at pi
    · rename_i a
      split at pj
      · rename_i b
        exact unique_slot h hi hj a b
      · omega
    · omega

#print axioms real_line_bound
#print axioms plan_budget
#print axioms pos_inj
#print axioms pos_onto

end SharedLine
