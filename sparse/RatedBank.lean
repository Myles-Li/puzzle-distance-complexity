-- 真实线路与变价，给每个事件中调用的每个槽单独选择局部窗口。
import sparse.RatedSweep
import sparse.RatedEpoch
namespace Rated
open SlideCore SlideNet RatedLine
open SharedLine (Spot Pull coord rot unrot swapSlots Anchored unswap same_coord)
open SharedLine.Spot
abbrev Rate := Nat → Nat → Nat

theorem relax2 {n z : Nat} {safe : Cell → Prop} {a b : Cell}
    (h : Aux n safe a b z) : Aux n safe a b (n+n) := by
  obtain ⟨o,w,h,u,v,fit,_,r⟩ := h
  refine ⟨o,w,h,u,v,fit,?_,r⟩
  unfold fits at fit
  omega

theorem relax3 {n z : Nat} {safe : Cell → Prop} {a b c : Cell}
    (h : Aux3 n safe a b c z) : Aux3 n safe a b c (n+n) := by
  obtain ⟨o,w,h,u,v,fit,_,r⟩ := h
  refine ⟨o,w,h,u,v,fit,?_,r⟩
  unfold fits at fit
  omega

def Valid (N L : Nat) : Spot → Prop
  | wire i => 0 < i ∧ i ≤ L
  | slot q => q < N

abbrev Map := Spot → Cell

structure Bank (n N L : Nat) (S : Rate) (safe : Cell → Prop) (s : Spec) (d : Nat → Nat) (b : Map) : Prop where
  bounds : Intervals s d N L
  inside : ∀ x, Valid N L x → SlideCore.inside n (b x)
  clean : ∀ x, Valid N L x → safe (b x)
  inj : ∀ x y, Valid N L x → Valid N L y → b x = b y → x = y
  terminal : ∀ t, t < N → Aux n safe (b (slot t)) (b (wire (d t))) (S t t)
  skip : ∀ t i, t < N → s t ≤ i → i < d t →
    dist (b (wire (i+1))) (b (wire i)) ≠ 1 →
    Aux n safe (b (wire (i+1))) (b (wire i)) 10
  reload : ∀ t i q, t < N → s t ≤ i → i < d t → q < t → d q = i →
    Aux3 n safe (b (wire (i+1))) (b (wire i)) (b (slot q)) (S t q)

variable {n N L K t i j q : Nat} {S : Rate} {safe : Cell → Prop}
  {s : Spec} {d : Nat → Nat} {b : Map} {A B : Board}

def project (b : Map) : Wire := fun i => b (wire i)
noncomputable def feed (b : Map) (s : Spec) (d : Nat → Nat) (t : Nat) : Wire :=
  fun i => b (swapSlots d (plan s d t) (wire i))

theorem pull_valid (ht : t < N) (bounds : Intervals s d N L) {x : Spot} (h : Valid N L x) :
    Valid N L (swapSlots d (plan s d t) x) := by
  cases x with
  | wire i =>
    cases e : plan s d t i with
    | none => simpa [swapSlots,e] using h
    | some q =>
      have a := (pull_legal e).2.2.1
      simp only [swapSlots,e,Valid]
      omega
  | slot q =>
    by_cases e : plan s d t (d q) = some q
    · have a := pull_legal e
      simp only [swapSlots,e,if_true,Valid]
      have b := bounds t ht
      constructor <;> omega
    simp only [swapSlots,e,if_false]
    exact h

theorem selected_spot (s : Spec) (d : Nat → Nat) (t i : Nat) :
    swapSlots d (plan s d t) (wire i) = wire i ∨
    ∃ q, plan s d t i = some q ∧ swapSlots d (plan s d t) (wire i) = slot q := by
  cases e : plan s d t i with
  | none => left; simp [swapSlots,e]
  | some q => right; exact ⟨q,rfl,by simp [swapSlots,e]⟩

theorem segment_valid (h : Intervals s d N L) (ht : t < N)
    (a : s t ≤ i) (z : i ≤ d t) : Valid N L (wire i) := by
  have b := h t ht
  exact ⟨by omega,by omega⟩

theorem pos_valid (h : Intervals s d N L) {x : Spot} (hx : Valid N L x) (ht : t ≤ N) :
    Valid N L (pos s d t x) := by
  induction t with
  | zero => exact hx
  | succ t ih =>
    have hv : Valid N L (staged s d t x) := pull_valid ht h (ih (by omega))
    rw [advance]
    cases eq : staged s d t x with
    | wire i =>
      rw [eq] at hv
      by_cases dest : i = d t
      · simp [rot,dest,Valid]; exact ht
      by_cases path : s t ≤ i ∧ i < d t
      · simp only [rot,dest,path,if_false,if_true]
        exact segment_valid h ht (by omega) (by omega)
      simpa [rot,dest,path] using hv
    | slot q =>
      rw [eq] at hv
      by_cases dest : q = t
      · simp only [rot,dest,if_true]
        exact segment_valid h ht (by omega) (h t ht).2.1
      simpa [rot,dest] using hv

theorem Bank.wire_distinct (g : Bank n N L S safe s d b)
    (vi : Valid N L (wire i)) (vj : Valid N L (wire j)) (ne : i ≠ j) :
    project b i ≠ project b j := fun eq => ne (Spot.wire.inj (g.inj _ _ vi vj eq))

theorem Bank.feed_distinct (g : Bank n N L S safe s d b) (ht : t < N)
    (vi : Valid N L (wire i)) (vj : Valid N L (wire j)) (ne : i ≠ j) :
    feed b s d t i ≠ feed b s d t j := by
  intro eq
  have e := g.inj _ _ (pull_valid ht g.bounds vi) (pull_valid ht g.bounds vj) eq
  have r := congrArg (coord d) e
  have a : Anchored d (plan s d t) := aligned s d _ _
  simp only [same_coord a] at r
  exact ne r

theorem Bank.feed_wire (g : Bank n N L S safe s d b) (ht : t < N)
    (vi : Valid N L (wire i)) (vj : Valid N L (wire j)) (ne : i ≠ j) :
    feed b s d t i ≠ project b j := by
  intro eq
  have e := g.inj _ _ (pull_valid ht g.bounds vi) vj eq
  have r := congrArg (coord d) e
  have a : Anchored d (plan s d t) := aligned s d _ _
  simp only [same_coord a] at r
  exact ne r

theorem Bank.slot_wire (g : Bank n N L S safe s d b) (ht : t < N)
    (vi : Valid N L (wire i)) : b (slot t) ≠ project b i := by
  intro eq
  have e := g.inj (slot t) _ ht vi eq
  contradiction

theorem Bank.slot_feed (g : Bank n N L S safe s d b) (ht : t < N)
    (vi : Valid N L (wire i)) : b (slot t) ≠ feed b s d t i := by
  intro eq
  have e := g.inj (slot t) _ ht (pull_valid ht g.bounds vi) eq
  rcases selected_spot s d t i with keep | ⟨q,pull,got⟩
  · rw [keep] at e; contradiction
  · rw [got] at e
    have : t = q := Spot.slot.inj e
    have := (pull_legal pull).2.2.1
    omega

theorem Bank.layout (g : Bank n N L S safe s d b) (ht : t < N) :
    Layout n (n+n) safe (b (slot t)) (project b) (feed b s d t) (s t) (d t) := by
  have v := fun i => segment_valid (i := i) g.bounds ht
  constructor
  · exact g.clean (slot t) ht
  · exact fun i a z => g.clean _ (segment_valid g.bounds ht a z)
  · exact fun i a z => g.inside _ (segment_valid g.bounds ht a z)
  · exact fun i a z => g.clean _ (pull_valid ht g.bounds (v i a (by omega)))
  · exact fun i a z => g.slot_wire ht (v i a z)
  · exact fun i a z => g.slot_feed ht (v i a (by omega))
  · exact fun i j ai zi aj zj => g.wire_distinct (v i ai zi) (v j aj zj)
  · exact fun i j ai zi aj zj => g.feed_wire ht (v i ai (by omega)) (v j aj zj)
  · exact fun i j ai zi aj zj => g.feed_distinct ht (v i ai (by omega)) (v j aj (by omega))
  · exact relax2 (g.terminal t ht)
  · exact fun i => g.skip t i ht
  · intro i lo hi ne
    rcases selected_spot s d t i with keep|⟨q,pull,got⟩
    · exact False.elim (ne (congrArg b keep))
    change Aux3 n safe _ _ (b (swapSlots _ _ _)) (n+n)
    rw [got]
    exact relax3 (g.reload t i q ht lo hi (pull_legal pull).2.2.1 (pull_legal pull).2.2.2)


def Far (b : Map) (L t : Nat) (x : Cell) : Prop :=
  (∀ i, 0 < i → i ≤ L → x ≠ b (wire i)) ∧ (∀ j, j ≤ t → x ≠ b (slot j))

abbrev NetSweep (safe : Cell → Prop) (s : Spec) (d : Nat → Nat) (b : Map) (t : Nat)
    (A B : Board) := Sweep safe (b (slot t)) (project b) (feed b s d t) (s t) (d t) A B

theorem Bank.far_fixed (g : Bank n N L S safe s d b) (ht : t < N)
    (r : NetSweep safe s d b t A B) {x : Cell} (good : safe x) (far : Far b L t x) :
    B x = A x := by
  have bound := g.bounds t ht
  apply r.keep x good (far.2 t (by omega))
  · intro i lo hi
    exact far.1 i (by omega) (by omega)
  · intro i lo hi
    unfold feed
    rcases selected_spot s d t i with keep|⟨q,pull,got⟩
    · rw [keep]; exact far.1 i (by omega) (by omega)
    · rw [got]; exact far.2 q (Nat.le_of_lt (pull_legal pull).2.2.1)

theorem Bank.match_wire (g : Bank n N L S safe s d b) (ht : t < N)
    (r : NetSweep safe s d b t A B) (vi : Valid N L (wire i)) :
    B (b (rot t (s t) (d t) (wire i))) =
      A (b (swapSlots d (plan s d t) (wire i))) := by
  by_cases path : s t ≤ i ∧ i < d t
  · simp only [rot,if_neg (show i ≠ d t from by omega),if_pos path]
    exact r.send i path.1 path.2
  have none : plan s d t i = none := by
    cases e : plan s d t i with
    | none => rfl
    | some q => exact False.elim (path ⟨(pull_legal e).1,(pull_legal e).2.1⟩)
  by_cases full : i = d t
  · subst i; simp only [rot,swapSlots,none,if_true]; exact r.last
  simp only [rot,swapSlots,none,if_neg path,if_neg full]
  exact r.keep _ (g.clean _ vi) (Ne.symm (g.slot_wire ht vi))
    (fun j lo hi => g.wire_distinct vi (segment_valid g.bounds ht lo hi) (by omega))
    (fun j lo hi => Ne.symm (g.feed_wire ht
      (segment_valid g.bounds ht lo (by omega)) vi (by omega)))

theorem Bank.match_slot (g : Bank n N L S safe s d b) (ht : t < N)
    (r : NetSweep safe s d b t A B) (vq : q < N) :
    B (b (rot t (s t) (d t) (slot q))) =
      A (b (swapSlots d (plan s d t) (slot q))) := by
  by_cases pull : plan s d t (d q) = some q
  · obtain ⟨lo,hi,earlier,_⟩ := pull_legal pull
    have picked : feed b s d t (d q) = b (slot q) := by simp [feed,swapSlots,pull]
    have ne : feed b s d t (d q) ≠ project b (d q) := by
      rw [picked]
      exact g.slot_wire vq (segment_valid g.bounds ht lo (by omega))
    have z := r.save (d q) lo hi ne
    rw [picked] at z
    simp only [rot,swapSlots,if_neg (show q ≠ t from by omega), if_pos pull]
    exact z
  simp only [swapSlots,if_neg pull]
  by_cases eq : q = t
  · subst q; simp only [rot,if_true]; exact r.first
  simp only [rot,if_neg eq]
  apply r.keep _ (g.clean (slot q) vq)
  · intro e; exact eq (Spot.slot.inj (g.inj (slot q) (slot t) vq ht e))
  · intro i lo hi; exact g.slot_wire vq (segment_valid g.bounds ht lo hi)
  · intro i lo hi
    unfold feed
    rcases selected_spot s d t i with keep|⟨a,used,got⟩
    · rw [keep]; exact g.slot_wire vq (segment_valid g.bounds ht lo (by omega))
    · rw [got]
      intro e
      have qa := Spot.slot.inj (g.inj (slot q) (slot a) vq
        (Nat.lt_trans (pull_legal used).2.2.1 ht) e)
      subst a
      exact pull (by rw [(pull_legal used).2.2.2];exact used)

noncomputable def charge (S : Rate) (s : Spec) (d : Nat → Nat) (t i : Nat) :=
  match plan s d t i with
  | none => 0
  | some q => S t q

noncomputable def bankPrice (K : Nat) (S : Rate) (s : Spec) (d : Nat → Nat) (b : Map) (t : Nat) :=
  K*(S t t) + partialCost K (charge S s d t) (project b) (feed b s d t) (s t) (d t)

theorem Bank.loadCost (g : Bank n N L S safe s d b) (ht : t < N) :
    ∀ i, s t ≤ i → i < d t → feed b s d t i ≠ project b i →
      Aux3 n safe (project b (i+1)) (project b i) (feed b s d t i) (charge S s d t i) := by
  intro i lo hi ne
  rcases selected_spot s d t i with keep|⟨q,pull,got⟩
  · exact False.elim (ne (congrArg b keep))
  simp only [feed,charge,pull,got,swapSlots]
  exact g.reload t i q ht lo hi (pull_legal pull).2.2.1 (pull_legal pull).2.2.2

def Transfer (N L : Nat) (safe : Cell → Prop) (s : Spec) (d : Nat → Nat) (b : Map)
    (t : Nat) (A B : Board) : Prop :=
  (∀ x, Valid N L x → B (b (pos s d (t+1) x)) = A (b (pos s d t x))) ∧
  (∀ x, safe x → Far b L t x → B x = A x)

theorem Bank.forward (g : Bank n N L S safe s d b) (ht : t < N)
    (jumps : BlankJump K) (pair : DoubleSwap K) (A : Board) :
    ∃ B, Run n A B (b (slot t)) (b (wire (s t))) (bankPrice K S s d b t) ∧
      Transfer N L safe s d b t A B := by
  obtain ⟨B,run,r⟩ := sweep_scaled jumps pair (g.layout ht) (g.terminal t ht) (g.loadCost ht) (g.bounds t ht).2.1 A
  refine ⟨B,run,?_,fun _ good far => g.far_fixed ht r good far⟩
  intro x hx
  have v := pos_valid g.bounds hx (Nat.le_of_lt ht)
  have eq : ∀ y, Valid N L y →
      B (b (rot t (s t) (d t) y)) = A (b (swapSlots d (plan s d t) y)) := by
    intro y vy
    cases y with
    | wire i => exact g.match_wire ht r vy
    | slot q => exact g.match_slot ht r vy
  rw [advance, eq (staged s d t x) (pull_valid ht g.bounds v)]
  have a : Anchored d (plan s d t) := aligned s d _ _
  simp only [staged,unswap a]

theorem Bank.backward (g : Bank n N L S safe s d b) (ht : t < N)
    (jumps : BlankJump K) (pair : DoubleSwap K) (B : Board) :
    ∃ A, Run n B A (b (wire (s t))) (b (slot t)) (bankPrice K S s d b t) ∧
      Transfer N L safe s d b t A B := by
  obtain ⟨C,r,eff,keep⟩ := g.forward ht jumps pair id
  obtain ⟨A,rr,back⟩ := inverse_run r B
  exact ⟨A,rr,fun x hx => (back _ _ (eff x hx)).symm,
    fun x hx far => (back _ _ (keep x hx far)).symm⟩

-- 未来槽仍为恒等。因此已进入运动的符号绝不会占用未来槽。
def Past (t : Nat) : Spot → Prop
  | wire _ => True
  | slot q => q < t

theorem only_past (h : Ordered s d t) {x : Spot} (hx : Past t x) :
    Past t (pos s d t x) := by
  cases e : pos s d t x with
  | wire _ => exact True.intro
  | slot q =>
    change q < t
    by_cases use : q < t
    · exact use
    have ne := pos_inj h _ _ (e.trans (future_stays s d t q (by omega)).symm)
    subst x
    exact hx

#print axioms Bank.forward
#print axioms Bank.backward
end Rated


