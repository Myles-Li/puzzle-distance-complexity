-- 带等级的实槽演练。轮换定义沿用 LineAction，选牌使用该时刻登记范围与右端点表。
import sparse.LineAction
import sparse.TimedGrade
import models.GridPrefix
namespace RatedLine
open SharedLine (Spot Position Pull Anchored coord swapSlots unswap same_coord
  rot unrot undo_rot redo_rot Injects finite_inj total total_mono total_add Step line_bound)
open SharedLine.Spot TimedDrain

structure Spec where
  start : Nat → Nat
  lo : Nat → Nat
  hi : Nat → Nat
  tags : Nat → Table

instance : CoeFun Spec (fun _ => Nat → Nat) := ⟨Spec.start⟩

def score (s : Spec) (d : Dest) (t i j : Nat) :=
  grade d (s.tags t) (s.lo t) (s.hi t) i j

def active (d : Dest) (P : Position) (t i j : Nat) :=
  j < t ∧ coord d (P (slot j)) = i ∧ i < d j

def eligible (s : Spec) (d : Dest) (P : Position) (t i q : Nat) : Prop :=
  s t ≤ i ∧ i < d t ∧ q < t ∧ d q = i ∧
    ∃ j, active d P t i j ∧ P (slot j) = slot q ∧
      (∀ p, active d P t i p → score s d t i p ≤ score s d t i j) ∧
      (∀ p, active d P t i p → P (slot p) = wire i → score s d t i p < score s d t i j)

theorem score_le (s : Spec) (d : Dest) (t i j : Nat) :
    score s d t i j ≤ 2 + (s.tags t i).length := by
  have := points_le (d j) (s.tags t i)
  unfold score grade
  split
  · split <;> omega
  · omega

theorem best {s : Spec} {d : Dest} {P : Position} {t i j : Nat}
    (a : active d P t i j) :
    ∃ q, active d P t i q ∧ ∀ p, active d P t i p → score s d t i p ≤ score s d t i q := by
  obtain ⟨q,hq,low⟩ := Freight.minimum
    (fun y => 2 + (s.tags t i).length - score s d t i y)
    (show ∃ y, active d P t i y from ⟨j,a⟩)
  refine ⟨q,hq,?_⟩
  intro p hp
  have u := low p hp
  have v := score_le s d t i q
  have w := score_le s d t i p
  omega

-- 同等级优先留原线格。只在有严格提升时才用旧槽。

noncomputable def pick (s : Spec) (d : Nat → Nat) (P : Position) (t : Nat) : Pull :=
  fun i => by
    let _ := Classical.propDecidable (∃ q, eligible s d P t i q)
    exact if h : ∃ q, eligible s d P t i q then some h.choose else none

theorem chosen {s : Spec} {d : Nat → Nat} {P : Position} {t i q : Nat}
    (e : pick s d P t i = some q) : eligible s d P t i q := by
  let _ := Classical.propDecidable (∃ q, eligible s d P t i q)
  unfold pick at e
  split at e
  · rename_i h
    have eq := Option.some.inj e
    subst q
    exact h.choose_spec
  · contradiction

theorem skipped {s : Spec} {d : Nat → Nat} {P : Position} {t i : Nat}
    (e : pick s d P t i = none) : ∀ q, ¬ eligible s d P t i q := by
  let _ := Classical.propDecidable (∃ q, eligible s d P t i q)
  intro q h
  unfold pick at e
  split at e
  · contradiction
  · rename_i h'
    exact h' ⟨q,h⟩

theorem aligned (s : Spec) (d : Nat → Nat) (P : Position) (t : Nat) :
    Anchored d (pick s d P t) := fun _ _ e => (chosen e).2.2.2.1

noncomputable def pos (s : Spec) (d : Nat → Nat) : Nat → Position
  | 0 => id
  | t+1 => fun p => rot t (s t) (d t)
      (swapSlots d (pick s d (pos s d t) t) (pos s d t p))

noncomputable def plan (s : Spec) (d : Nat → Nat) (t : Nat) : Pull :=
  pick s d (pos s d t) t

noncomputable def staged (s : Spec) (d : Nat → Nat) (t : Nat) : Position :=
  fun p => swapSlots d (plan s d t) (pos s d t p)

noncomputable def atTime (s : Spec) (d : Nat → Nat) (t j : Nat) :=
  coord d (pos s d t (slot j))

theorem advance (s : Spec) (d : Nat → Nat) (t : Nat) (p : Spot) :
    pos s d (t+1) p = rot t (s t) (d t) (staged s d t p) := by
  rw [pos]
  rfl

variable {s : Spec} {d : Nat → Nat} {t j q i : Nat}

theorem future_stays (s : Spec) (d : Nat → Nat) (t q : Nat) (h : t ≤ q) :
    pos s d t (slot q) = slot q := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have no : plan s d t (d q) ≠ some q := by
      intro e
      have a := (chosen e).2.2.1
      omega
    rw [advance]
    simp [staged, ih (by omega), swapSlots, no, rot, show q ≠ t from by omega]

theorem staged_future (s : Spec) (d : Nat → Nat) (t q : Nat) (h : t ≤ q) :
    staged s d t (slot q) = slot q := by
  have no : plan s d t (d q) ≠ some q := by
    intro e
    have a := (chosen e).2.2.1
    omega
  simp [staged, future_stays s d t q h, swapSlots, no]

theorem inserted (s : Spec) (d : Nat → Nat) (t : Nat) :
    pos s d (t+1) (slot t) = wire (s t) := by
  rw [advance, staged_future s d t t (Nat.le_refl _)]
  simp [rot]

def Ordered (s : Spec) (d : Nat → Nat) (t : Nat) : Prop :=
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

theorem stationary (s : Spec) (d : Nat → Nat) (t : Nat) (p : Spot) :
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

theorem newborn (s : Spec) (d : Nat → Nat) (t : Nat) : atTime s d (t+1) t = s t := by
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
    ∃ q, q < t ∧ staged s d t (slot q) = wire i ∧ i < d q ∧
      score s d t i j ≤ score s d t i q := by
  have ja : active d (pos s d t) t i j := ⟨hj,wherej,wants⟩
  cases e : plan s d t i with
  | some a =>
    obtain ⟨_,_,_,da,q,aq,rq,m,_⟩ := chosen e
    exact ⟨q,aq.1,by simp [staged,rq,swapSlots,da,e],aq.2.2,m _ ja⟩
  | none =>
    obtain ⟨u,hu,m⟩ := best (s:=s) ja
    by_cases same : ∃ q, active d (pos s d t) t i q ∧ pos s d t (slot q) = wire i ∧
        score s d t i u ≤ score s d t i q
    · obtain ⟨q,aq,rq,ge⟩ := same
      exact ⟨q,aq.1,by simp [staged,rq,swapSlots,e],aq.2.2,Nat.le_trans (m _ ja) ge⟩
    have low : ∀ p, active d (pos s d t) t i p → pos s d t (slot p) = wire i →
        score s d t i p < score s d t i u :=
      fun p ap ep => Nat.lt_of_not_le (fun hi => same ⟨p,ap,ep,hi⟩)
    have coordU := hu.2.1
    cases loc : pos s d t (slot u) with
    | wire a =>
      simp only [loc,coord] at coordU
      subst a
      exact False.elim (Nat.lt_irrefl _ (low u hu loc))
    | slot a =>
      simp only [loc,coord] at coordU
      have old : a < t := by
        by_cases lt : a < t
        · exact lt
        have j1 := pos_inj h _ _ (loc.trans (future_stays s d t a (by omega)).symm)
        have : u = a := Spot.slot.inj j1
        have := hu.1
        omega
      exact False.elim (skipped e a ⟨left,right,old,coordU,u,hu,loc,m,low⟩)

theorem serve (h : Ordered s d t) (left : s t ≤ i) (right : i < d t)
    (hj : j < t) (wherej : atTime s d t j = i) (wants : i < d j) :
    ∃ q, q < t ∧ atTime s d t q = i ∧ i < d q ∧ i < atTime s d (t+1) q ∧
      score s d t i j ≤ score s d t i q := by
  obtain ⟨q,lt,placed,goal,rate⟩ := load_ready h left right hj wherej wants
  refine ⟨q,lt,?_,goal,?_,rate⟩
  · unfold atTime
    rw [← stationary, placed, coord]
  · unfold atTime
    rw [advance, placed]
    simp [rot, coord, show i ≠ d t from by omega, left, right]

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


def Intervals (s : Spec) (d : Nat → Nat) (N L : Nat) : Prop :=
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
    obtain ⟨q,a,b,c,w,_⟩ := serve (h.ord t (by omega)) left right hj atj wants
    exact ⟨q,a,b,c,w⟩
  · exact fun t ht => local_budget (h.ord (t+1) ht)

theorem real_line_bound (h : Intervals s d N L) :
    total N (fun j => (d j - atTime s d N j) + (atTime s d N j - d j)) + L ≤ L * L :=
  line_bound (real_step h)



theorem pull_legal (e : plan s d t i = some q) :
    s t ≤ i ∧ i < d t ∧ q < t ∧ d q = i := by
  obtain ⟨a,b,c,g,_⟩ := chosen e
  exact ⟨a,b,c,g⟩

def Window (s : Spec) (lo hi l r : Nat) (u : Table) :=
  ∀ t, l ≤ t → t < l+r → s.lo t = lo ∧ s.hi t=hi ∧ s.tags t=u

theorem best_window (h : Intervals s d N L) {lo hi l r : Nat} {u : Table}
    (endW : l+r ≤ N) (w : Window s lo hi l r u) :
    Highest d (atTime s d) u lo hi l r := by
  intro t lt tr x tx xd j jt atj mj
  rw [newborn] at tx
  obtain ⟨q,a,b,_,c,dq⟩ := serve (h.ord t (by omega)) tx xd jt atj mj
  obtain ⟨l1,h1,t1⟩ := w _ lt tr
  unfold score at dq
  rw [l1,h1,t1] at dq
  exact ⟨q,a,b,c,dq⟩

theorem physical_clean (h : Intervals s d N L) {lo hi l r a b : Nat} {u : Table}
    (ha : 1 ≤ a) (ab : a ≤ b) (hb : b ≤ L)
    (hs : hi ≤ l) (endW : l+r ≤ N) (w : Window s lo hi l r u)
    (initial : ∀ j, marked d lo hi b j → a ≤ atTime s d l j)
    (mem : ∀ x, a ≤ x → x < b → b ∈ u x)
    (supply : 2*b ≤ hits d (atTime s d) a b l r) :
    ∀ j, marked d lo hi b j → b ≤ atTime s d (l+r) j :=
  clear_highest (real_step h) ha ab hb hs endW initial (best_window h endW w) mem supply

#print axioms physical_clean
#print axioms real_line_bound
end RatedLine
