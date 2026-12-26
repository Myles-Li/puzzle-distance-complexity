-- SPDX-License-Identifier: MIT
-- Demaine–Rudoy 的四度构图，平行边有各自独立的身份。
-- 根为 none。true 侧是出端，false 侧是入端。
import ContactTree
import Marked
namespace DirectedTRVB
open CutTree Marked
abbrev V (W : Type) := Option W
abbrev Edge (W : Type) := Arc (V W)

structure Digraph (W : Type) extends Data (V W) where
  slot : Edge W → Bool
  back : ∀ e, entering (target e) (slot e) = e
  forward : ∀ v i, slot (entering v i) = i

inductive Hub (W : Type) where
  | arc (e : Edge W)
  | q (w : W) (s : Bool)
  | p (w : W) (s : Bool)
  deriving DecidableEq

inductive Tube (W : Type) where
  | direct (v : V W) (s : Bool)
  | twin (s : Bool)
  | spoke (w : W) (s i : Bool)
  | center (w : W)
  | tooth (w : W) (s : Bool)
  | rail (w : W) (i : Fin 3)
  deriving DecidableEq

variable {W : Type} (d : Digraph W)
open Hub Tube

def attach : V W → Bool → Bool → Tube W
  | none, s, _ => twin s
  | some w, s, i => spoke w s i

def port (v : V W) (s i : Bool) : Edge W :=
  if s then (v,i) else d.entering v i

def arms : Hub W → List (Tube W)
  | arc e => [direct e.1 true, attach e.1 true e.2,
               direct (d.target e) false, attach (d.target e) false (d.slot e)]
  | q w s => [spoke w s false, spoke w s true, center w, tooth w s]
  | p w s => [tooth w s, rail w 0, rail w 1, rail w 2]

theorem four (a : Hub W) : (arms d a).length = 4 := by cases a <;> rfl

theorem port_inj {v : V W} {s i j : Bool}
    (h : port d v s i = port d v s j) : i = j := by
  cases s
  · have hh := congrArg d.slot h
    simp only [port, Bool.false_eq_true, ↓reduceIte, d.forward] at hh
    exact hh
  · exact congrArg Prod.snd h

theorem direct_mem (v : V W) (s i : Bool) :
    direct v s ∈ arms d (arc (port d v s i)) := by
  cases s <;> simp [port,arms,d.correct]

theorem attach_mem (v : V W) (s i : Bool) :
    attach v s i ∈ arms d (arc (port d v s i)) := by
  cases s <;> simp [port,arms,d.correct,d.forward]

theorem not_attach (v t : V W) (s b i : Bool) : direct v s ≠ attach t b i := by
  cases t <;> simp [attach]

theorem direct_iff (a : Hub W) (v : V W) (s : Bool) :
    direct v s ∈ arms d a ↔ ∃ i, a = arc (port d v s i) := by
  constructor
  · intro h
    cases a with
    | q | p => simp [arms] at h
    | arc e =>
      simp only [arms,List.mem_cons,List.not_mem_nil,not_attach,or_false,false_or] at h
      rcases h with h | h
      · cases h
        exact ⟨e.2,rfl⟩
      · cases h
        exact ⟨d.slot e,congrArg arc (d.back e).symm⟩
  · rintro ⟨i,rfl⟩
    exact direct_mem d _ _ _

theorem rail_iff (a : Hub W) (w : W) (i : Fin 3) :
    rail w i ∈ arms d a ↔ ∃ s, a = p w s := by
  have ii : i = 0 ∨ i = 1 ∨ i = 2 := by
    rcases i with ⟨n,hn⟩
    cases n with
    | zero => exact Or.inl rfl
    | succ n =>
      cases n with
      | zero => exact .inr (.inl rfl)
      | succ n =>
        cases n with
        | zero => exact .inr (.inr rfl)
        | succ => omega
  cases a with
  | arc e => cases a : e.1 <;> cases b : d.target e <;> simp [arms,a,b,attach]
  | q => simp [arms]
  | p y s => rcases ii with rfl | rfl | rfl <;> simp [arms,eq_comm]

theorem tooth_iff (a : Hub W) (w : W) (s : Bool) :
    tooth w s ∈ arms d a ↔ a = p w s ∨ a = q w s := by
  cases a with
  | arc e => cases a : e.1 <;> cases b : d.target e <;> simp [arms,a,b,attach]
  | q | p => simp [arms,eq_comm]

variable {d} {K : Hub W → Prop}

-- 每条管必须接触某个保留交口，否则其单点颜色能分离全图。
theorem touches (joined : Joined (arms d) K) (x : Tube W) :
    ∃ a, K a ∧ x ∈ arms d a := by
  apply Classical.byContradiction
  intro h
  have every : ∀ y : Tube W, y = x := by
    intro y
    apply joined (fun z => z = x) _ x y rfl
    intro a ha i hi j hj
    exact ⟨fun e => False.elim (h ⟨a,ha,e ▸ hi⟩),
      fun e => False.elim (h ⟨a,ha,e ▸ hj⟩)⟩
  exact nomatch (every (twin true)).trans (every (twin false)).symm

theorem no_parallel (cuts : Cuts (arms d) K) {a b : Hub W} {i j : Tube W}
    (ha : K a) (hb : K b) (ne : b ≠ a) (ia : i ∈ arms d a) (ja : j ∈ arms d a)
    (ib : i ∈ arms d b) (jb : j ∈ arms d b) (diff : i ≠ j) : False := by
  obtain ⟨f,flat,single⟩ := cuts a ha i ia
  exact diff (((single j ja).mp ((flat b hb ne i ib j jb).mp ((single i ia).mpr rfl))).symm)

theorem pair_p (joined : Joined (arms d) K) (cuts : Cuts (arms d) K)
    (w : W) (s : Bool) : K (p w (!s)) ↔ ¬ K (p w s) := by
  constructor
  · intro h h'
    exact no_parallel (i := rail w 0) (j := rail w 1) cuts h h'
      (by cases s <;> simp) (by simp [arms]) (by simp [arms])
      (by simp [arms]) (by simp [arms]) (by intro e; have h01 := (Tube.rail.inj e).2; exact (by decide : (0 : Fin 3) ≠ 1) h01)
  · intro h
    obtain ⟨a,ha,mem⟩ := touches joined (rail w 0)
    obtain ⟨t,rfl⟩ := (rail_iff d a w 0).mp mem
    cases s <;> cases t <;> first | exact ha | exact False.elim (h ha)

-- 若 Q_s 碎，P_s 被迫保留，P_(!s) 碎。三个平行管与齿管便成孤立分量。
theorem keep_q (joined : Joined (arms d) K) (cuts : Cuts (arms d) K)
    (w : W) (s : Bool) : K (q w s) := by
  apply Classical.byContradiction
  intro h
  have kp : K (p w s) := by
    obtain ⟨a,ha,mem⟩ := touches joined (tooth w s)
    rcases (tooth_iff d a w s).mp mem with rfl | rfl
    · exact ha
    · exact False.elim (h ha)
  let f := fun t : Tube W => t = tooth w s ∨ ∃ i, t = rail w i
  have force : ∀ a, K a → ∀ t, t ∈ arms d a → f t → a = p w s := by
    intro a ka t mt ft
    rcases ft with rfl | ⟨i,rfl⟩
    · exact ((tooth_iff d a w s).mp mt).resolve_right (fun e => h (e ▸ ka))
    · obtain ⟨b,rfl⟩ := (rail_iff d a w i).mp mt
      have bne : b ≠ !s := fun e => (pair_p joined cuts w s).mp (e ▸ ka) kp
      cases b <;> cases s <;> simp_all only [Bool.not_true,Bool.not_false,ne_eq,
        not_true_eq_false]
  have fp : ∀ t, t ∈ arms d (p w s) → f t := by
    intro t mt
    simp only [arms,List.mem_cons,List.not_mem_nil,or_false] at mt
    rcases mt with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨0,rfl⟩
    · exact Or.inr ⟨1,rfl⟩
    · exact Or.inr ⟨2,rfl⟩
  have bad : f (twin true) := by
    apply joined f _ (tooth w s) (twin true) (Or.inl rfl)
    intro a ka i mi j mj
    exact ⟨fun hi => fp j ((force a ka i mi hi) ▸ mj),
      fun hj => fp i ((force a ka j mj hj) ▸ mi)⟩
  simp [f] at bad

theorem pair_arc (joined : Joined (arms d) K) (cuts : Cuts (arms d) K)
    (v : V W) (s : Bool) :
    K (arc (port d v s false)) ↔ ¬ K (arc (port d v s true)) := by
  constructor
  · intro ka kb
    let a := arc (port d v s false)
    let b := arc (port d v s true)
    have ne : b ≠ a := fun e => Bool.noConfusion (port_inj d (Hub.arc.inj e))
    obtain ⟨f,flat,single⟩ := cuts a ka _ (direct_mem d v s false)
    have h1 : f (attach v s true) :=
      (flat b kb ne _ (direct_mem d v s true) _ (attach_mem d v s true)).mp
        ((single _ (direct_mem d v s false)).mpr rfl)
    have h0 : f (attach v s false) := by
      cases v with
      | none => exact h1
      | some w => exact (flat (q w s) (keep_q joined cuts w s) (by simp [a])
          _ (by simp [attach,arms]) _ (by simp [attach,arms])).mp h1
    exact not_attach v v s s false (((single _ (attach_mem d v s false)).mp h0).symm)
  · intro h
    obtain ⟨a,ha,mem⟩ := touches joined (direct v s)
    obtain ⟨i,rfl⟩ := (direct_iff d a v s).mp mem
    cases i
    · exact ha
    · exact False.elim (h ha)


def Orbit (d : Digraph W) (k : Edge W → Bool) : Prop :=
  Out k ∧ Inp d.toData k ∧ AllReach (Step (Marked.next d.toData k))

variable {k : Edge W → Bool}

theorem local_choice (joined : Joined (arms d) K) (cuts : Cuts (arms d) K)
    (keep : ∀ e, K (arc e) ↔ k e = true) :
    Out k ∧ Inp d.toData k := by
  have diff : ∀ v s, k (port d v s false) ≠ k (port d v s true) := by
    intro v s eq
    have h := pair_arc joined cuts v s
    rw [keep,keep,eq] at h
    exact (fun a => (h.mp a) a) (h.mpr (fun a => (h.mp a) a))
  exact ⟨fun v => diff v true,fun v => diff v false⟩

theorem walk_ne {f : V W → V W} (w : W) :
    Walk (Step f) (some w) none ↔ Walk (Step f) (f (some w)) none := by
  constructor
  · intro h
    cases h with
    | cons e h =>
      change f (some w) = _ at e
      rw [e]
      exact h
  · exact fun h => .cons (y := f (some w)) rfl h

theorem flat_four {T : Type} {f : T → Prop} {i j t l : T}
    (h₁ : f i ↔ f j) (h₂ : f i ↔ f t) (h₃ : f i ↔ f l) :
    Flat f [i,j,t,l] := by
  have all : ∀ a, a ∈ [i,j,t,l] → (f i ↔ f a) := by
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · rfl
    · exact h₁
    · exact h₂
    · exact h₃
  exact fun x hx y hy => (all x hx).symm.trans (all y hy)

-- 从任一保留解恢复唯一的有向圈。根的入、出侧在删中心后允许有不同颜色。
theorem contract (joined : Joined (arms d) K) (cuts : Cuts (arms d) K)
    (keep : ∀ e, K (arc e) ↔ k e = true) : Orbit d k := by
  obtain ⟨ho,hi⟩ := local_choice joined cuts keep
  let fn := Marked.next d.toData k
  let go := fun v => Walk (Step fn) v none
  let side : V W → Bool → Prop := fun v s =>
    match v, s with
    | none,true => go (fn none)
    | _,_ => go v
  let color : Tube W → Prop := fun t =>
    match t with
    | direct v s => side v s
    | twin s => side none s
    | spoke w _ _ | center w | tooth w _ | rail w _ => go (some w)
  have attachColor (v : V W) (s i : Bool) :
      color (direct v s) ↔ color (attach v s i) := by
    cases v <;> cases s <;> rfl
  have south (v : V W) : color (direct v false) ↔ go v := by cases v <;> rfl
  have north (v : V W) : color (direct v true) ↔ go (fn v) := by
    cases v with
    | none => rfl
    | some w => exact walk_ne w
  have flat : ∀ a, K a → Flat color (arms d a) := by
    intro a ha
    cases a with
    | q w s => exact flat_four Iff.rfl Iff.rfl Iff.rfl
    | p w s => exact flat_four Iff.rfl Iff.rfl Iff.rfl
    | arc e =>
      have same : fn e.1 = d.target e :=
        congrArg d.target (chosen_of_true ho ((keep e).mp ha))
      have reach : color (direct e.1 true) ↔ color (direct (d.target e) false) := by
        rw [north,south,same]
      exact flat_four (attachColor _ _ _) reach (reach.trans (attachColor _ _ _))
  refine ⟨ho,hi,one_orbit (next_injective ho hi) none ?_⟩
  intro v
  exact (south v).mp (joined color flat (direct none false) (direct v false)
    ((south none).mpr (Walk.refl _)))

-- 从环构造一个具体的保留解。局部四点件统一保留 P₁。
def kept (k : Edge W → Bool) : Hub W → Prop
  | arc e => k e = true
  | q _ _ => True
  | p _ i => i = true

theorem selected_port (h : Orbit d k) (v : V W) (s : Bool) :
    ∃ i, k (port d v s i) = true := by
  have ne : k (port d v s false) ≠ k (port d v s true) := by
    cases s
    · exact h.2.1 v
    · exact h.1 v
  cases eq : k (port d v s true)
  · refine ⟨false,?_⟩
    cases ee : k (port d v s false)
    · exact False.elim (ne (ee.trans eq.symm))
    · rfl
  · exact ⟨true,eq⟩

theorem propagate {T : Type} {f : T → T} {P : T → Prop}
    (step : ∀ v, P v → P (f v)) {x y : T} (w : Walk (Step f) x y) : P x → P y := by
  induction w with
  | refl => exact id
  | @cons x y z e _ ih =>
    change f x = y at e
    subst y
    exact fun h => ih (step x h)

theorem expand (h : Orbit d k) : Joined (arms d) (kept k) := by
  intro c flat
  have localArc (v : V W) (s : Bool) :
      ∃ i, c (direct v s) ↔ c (attach v s i) := by
    obtain ⟨i,hi⟩ := selected_port h v s
    exact ⟨i,flat (arc (port d v s i)) hi _ (direct_mem d v s i) _ (attach_mem d v s i)⟩
  have spokeEq (w : W) (s i : Bool) : c (spoke w s i) ↔ c (center w) := by
    exact flat (q w s) True.intro _ (by cases i <;> simp [arms]) _ (by simp [arms])
  have centerEq (w : W) (s : Bool) : c (direct (some w) s) ↔ c (center w) := by
    obtain ⟨i,e⟩ := localArc (some w) s
    exact e.trans (spokeEq _ _ _)
  let fn := Marked.next d.toData k
  have connects (v : V W) : c (direct v true) ↔ c (direct (fn v) false) :=
    flat (arc (chosen k v)) (chosen_true h.1 v) _ (by simp [arms,chosen])
        _ (by simp [arms,fn,Marked.next])
  let R := c (direct none true)
  let P := fun v => R ↔ c (direct v true)
  have directOut (v : V W) : P v := by
    apply propagate (P := P) _ (h.2.2 none v) Iff.rfl
    intro v hv
    have hv' := hv.trans (connects v)
    change P (fn v)
    cases eq : fn v with
    | none => rfl
    | some w =>
      rw [eq] at hv'
      exact hv'.trans ((centerEq w false).trans (centerEq w true).symm)
  have directIn (v : V W) : R ↔ c (direct v false) := by
    obtain ⟨u,hu⟩ := next_surjective h.1 h.2.1 v
    subst v
    exact (directOut u).trans (connects u)
  have both (v : V W) (s : Bool) : R ↔ c (direct v s) := by
    cases s
    · exact directIn v
    · exact directOut v
  have middle (w : W) : R ↔ c (center w) := (directOut (some w)).trans (centerEq w true)
  have teeth (w : W) (s : Bool) : R ↔ c (tooth w s) :=
    (middle w).trans (flat (q w s) True.intro _ (by simp [arms]) _ (by simp [arms]))
  have all (x : Tube W) : R ↔ c x := by
    cases x with
    | direct v s => exact both v s
    | twin s =>
      obtain ⟨_,e⟩ := localArc none s
      exact (both none s).trans e
    | spoke w s i => exact (middle w).trans (spokeEq w s i).symm
    | center w => exact middle w
    | tooth w s => exact teeth w s
    | rail w i =>
      exact (teeth w true).trans (flat (p w true) rfl _ (by simp [arms]) _
        ((rail_iff d (p w true) w i).mpr ⟨true,rfl⟩))
  exact fun x y hx => (all y).mp ((all x).mpr hx)

end DirectedTRVB

