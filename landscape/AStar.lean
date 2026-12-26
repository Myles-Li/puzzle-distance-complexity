/-
SPDX-License-Identifier: MIT
有限分支、非负整数启发值的 A*。允许非一致估价和严格改进后重开。
实现使用无序队列表。额外的已展开历史仅用于保留查询记录和已知代价。
-/
import Search
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
namespace OptimalSearch
namespace AStar

variable {X : Type}

structure Node (X : Type) where
  x : X
  g : Nat
  deriving DecidableEq

def score (h : X → Nat) (scale : Nat) (u : Node X) := scale*u.g + h u.x

structure State (X : Type) where
  queue : List (Node X)
  history : List (Node X)

def init (s : X) : State X := ⟨[⟨s,0⟩],[]⟩

def Witness (l : List (Node X)) (x : X) (k : Nat) : Prop :=
  ∃ u, u∈l ∧ u.x=x ∧ u.g≤k

def Known (past q : List (Node X)) (x : X) (k : Nat) :=
  Witness past x k ∨ Witness q x k

def Minimum (h : X → Nat) (scale : Nat) (q : List (Node X)) (u : Node X) :=
  u∈q ∧ ∀ v, v∈q → score h scale u ≤ score h scale v

-- 逐项比较，平局取较靠前的项。下面的运行关系允许任选最小项。
def pick (h : X → Nat) (scale : Nat) : List (Node X) → Option (Node X)
  | [] => none
  | a::q => match pick h scale q with
    | none => some a
    | some b => if score h scale a ≤ score h scale b then some a else some b

theorem pick_empty (h : X → Nat) (scale : Nat) (q : List (Node X))
    (he : pick h scale q = none) : q=[] := by
  cases q with
  | nil => rfl
  | cons a q =>
    simp only [pick] at he
    split at he
    · contradiction
    · split at he <;> contradiction

theorem pick_minimum (h : X → Nat) (scale : Nat) {q : List (Node X)} {u : Node X}
    (hp : pick h scale q = some u) : Minimum h scale q u := by
  induction q generalizing u with
  | nil => contradiction
  | cons a q ih =>
    cases e : pick h scale q with
    | none =>
      have := pick_empty h scale q e
      subst q
      simp [pick] at hp
      subst u
      simp [Minimum]
    | some v =>
      obtain ⟨hv,least⟩ := ih e
      by_cases hle : score h scale a ≤ score h scale v
      · simp [pick,e,hle] at hp
        subst u
        refine ⟨by simp,?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with hza|hz
        · rw [hza]; exact Nat.le_refl _
        · exact Nat.le_trans hle (least z hz)
      · simp [pick,e,hle] at hp
        subst u
        refine ⟨by simp [hv],?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with hza|hz
        · rw [hza]; omega
        · exact least z hz

variable [DecidableEq X]

-- 见过同盘且代价不大于候选时跳过。否则删去队中旧记录并重新入队。
def seen (x : X) (k : Nat) : List (Node X) → Bool
  | [] => false
  | a::q => decide (a.x=x ∧ a.g≤k) || seen x k q

def retain (q : List (Node X)) (x : X) :=
  q.filter (fun u => decide (u.x ≠ x))

def relax (past q : List (Node X)) (a : Node X) :=
  if seen a.x a.g past || seen a.x a.g q then q else a::retain q a.x

def visitAll (past : List (Node X)) (cost : Nat) :
    List (Node X) → List X → List (Node X)
  | q, [] => q
  | q, x::ys => visitAll past cost (relax past q ⟨x,cost⟩) ys

def expand (next : X → List X) (st : State X) (u : Node X) : State X :=
  let past := u::st.history
  ⟨visitAll past (u.g+1) (retain st.queue u.x) (next u.x),past⟩

theorem seen_iff (x : X) (k : Nat) (q : List (Node X)) :
    seen x k q = true ↔ Witness q x k := by
  induction q with
  | nil => simp [seen,Witness]
  | cons a q ih =>
    simp only [seen,Bool.or_eq_true,decide_eq_true_eq,ih]
    constructor
    · rintro (⟨e,g⟩|⟨u,hu,e,g⟩)
      · exact ⟨a,by simp,e,g⟩
      · exact ⟨u,by simp [hu],e,g⟩
    · rintro ⟨u,hu,e,g⟩
      rcases List.mem_cons.mp hu with h|h
      · subst u; exact Or.inl ⟨e,g⟩
      · exact Or.inr ⟨u,h,e,g⟩

theorem mem_retain (q : List (Node X)) (x : X) (u : Node X) :
    u ∈ retain q x ↔ u∈q ∧ u.x≠x := by
  simp [retain,List.mem_filter]

theorem skip_iff (past q : List (Node X)) (a : Node X) :
    (seen a.x a.g past || seen a.x a.g q) = true ↔ Known past q a.x a.g := by
  simp [Known,seen_iff]

theorem relax_new (past q : List (Node X)) (a : Node X) :
    Known past (relax past q a) a.x a.g := by
  unfold relax
  split
  · next he => exact (skip_iff past q a).mp he
  · exact Or.inr ⟨a,by simp,rfl,Nat.le_refl _⟩

theorem relax_preserves {past q : List (Node X)} {x : X} {k : Nat}
    (a : Node X) (old : Known past q x k) : Known past (relax past q a) x k := by
  unfold relax
  split
  · exact old
  next better =>
    have h := mt (skip_iff past q a).mpr better
    rcases old with old|⟨u,hu,e,g⟩
    · exact Or.inl old
    by_cases eq : u.x=a.x
    · have ha : a.g<u.g := by
        by_cases w : u.g≤a.g
        · exact False.elim (h (Or.inr ⟨u,hu,eq,w⟩))
        · omega
      exact Or.inr ⟨a,by simp,eq.symm.trans e,by omega⟩
    · exact Or.inr ⟨u,List.mem_cons.mpr (Or.inr ((mem_retain q a.x u).mpr ⟨hu,eq⟩)),e,g⟩

theorem batch_preserves {past q : List (Node X)} {x : X} {k : Nat}
    (g : Nat) (ys : List X) (old : Known past q x k) :
    Known past (visitAll past g q ys) x k := by
  induction ys generalizing q with
  | nil => exact old
  | cons _ _ ih => exact ih (relax_preserves _ old)

theorem batch_new (past q : List (Node X)) (g : Nat) (ys : List X) (x : X)
    (member : x∈ys) : Known past (visitAll past g q ys) x g := by
  induction ys generalizing q with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp member with eq|h
    · subst y
      exact batch_preserves g ys (relax_new past q ⟨x,g⟩)
    · exact ih _ h

-- 队列上的可达性、相对已展开代价的严格改善和同盘代价唯一性。
def Valid (E : X → X → Prop) (s : X) (l : List (Node X)) :=
  ∀ u, u∈l → Walk E s u.g u.x
def Fresh (past q : List (Node X)) :=
  ∀ u, u∈q → ¬Witness past u.x u.g
def Unique (q : List (Node X)) :=
  ∀ u v, u∈q → v∈q → u.x=v.x → u.g=v.g
def Good (E : X → X → Prop) (s : X) (past q : List (Node X)) :=
  Valid E s q ∧ Fresh past q ∧ Unique q

variable {E : X → X → Prop} {s t : X} {past q : List (Node X)}
variable {next : X → List X}

theorem good_relax (good : Good E s past q) (a : Node X)
    (path : Walk E s a.g a.x) : Good E s past (relax past q a) := by
  unfold relax
  split
  · exact good
  next improve =>
    obtain ⟨valid,fresh,unique⟩ := good
    have h := mt (skip_iff past q a).mpr improve
    refine ⟨?_,?_,?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with e|e
      · subst z; exact path
      · exact valid _ ((mem_retain q _ _).mp e).1
    · intro z hz
      rcases List.mem_cons.mp hz with e|e
      · subst z; exact fun w => h (Or.inl w)
      · exact fresh _ ((mem_retain q _ _).mp e).1
    · intro u v hu hv eq
      rcases List.mem_cons.mp hu with e|e
      · subst u
        rcases List.mem_cons.mp hv with f|f
        · subst v; rfl
        · exact False.elim (((mem_retain q _ _).mp f).2 eq.symm)
      obtain ⟨old,ne⟩ := (mem_retain q _ _).mp e
      rcases List.mem_cons.mp hv with f|f
      · subst v; contradiction
      · exact unique _ _ old ((mem_retain q _ _).mp f).1 eq

theorem good_visit (good : Good E s past q) (g : Nat) (ys : List X)
    (paths : ∀ y, y∈ys → Walk E s g y) : Good E s past (visitAll past g q ys) := by
  induction ys generalizing q with
  | nil => exact good
  | cons x ys ih =>
    have p := paths x (by simp)
    exact ih (good_relax good ⟨x,g⟩ p) (fun y h => paths y (by simp [h]))

theorem good_after_pop (good : Good E s past q) (u : Node X) :
    Good E s (u::past) (retain q u.x) := by
  obtain ⟨v,f,k⟩ := good
  refine ⟨fun z h => v z ((mem_retain q _ _).mp h).1,?_,?_⟩
  · intro z h
    obtain ⟨old,ne⟩ := (mem_retain q _ _).mp h
    rintro ⟨w,hw,e,g⟩
    rcases List.mem_cons.mp hw with hw|hw
    · subst w; exact ne e.symm
    · exact f z old ⟨w,hw,e,g⟩
  · intro z w hz hw eq
    exact k z w ((mem_retain q _ _).mp hz).1 ((mem_retain q _ _).mp hw).1 eq

theorem known_after_pop {u : Node X} (un : Unique q) (hu : u∈q)
    {x : X} {g : Nat} (known : Known past q x g) :
    Known (u::past) (retain q u.x) x g := by
  rcases known with ⟨z,hz,e,w⟩|⟨z,hz,e,w⟩
  · exact Or.inl ⟨z,by simp [hz],e,w⟩
  by_cases eq : z.x=u.x
  · have h := un z u hz hu eq
    exact Or.inl ⟨u,by simp,eq.symm.trans e,by omega⟩
  · exact Or.inr ⟨z,(mem_retain q _ z).mpr ⟨hz,eq⟩,e,w⟩

-- 这五项全从实现证明。后继覆盖不作为算法的假设。
structure Inv (E : X → X → Prop) (s t : X) (st : State X) : Prop where
  queueOk : Good E s st.history st.queue
  pastOk : Valid E s st.history
  noGoal : ∀ u, u∈st.history → u.x≠t
  start : Known st.history st.queue s 0
  children : ∀ u, u∈st.history → ∀ y, E u.x y →
      Known st.history st.queue y (u.g+1)

theorem initial (E : X → X → Prop) (s t : X) : Inv E s t (init s) := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_⟩
  · intro u hu
    simp [init] at hu
    subst u
    exact .root
  · simp [Fresh,init,Witness]
  · intro u v hu hv
    simp [init] at hu hv
    subst u; subst v
    exact fun _ => rfl
  · simp [Valid,init]
  · simp [init]
  · exact Or.inr ⟨⟨s,0⟩,by simp [init],rfl,Nat.le_refl _⟩
  · simp [init]

variable {st : State X} {u : Node X}

theorem after_expand (enum : Enumerates E next) (iv : Inv E s t st)
    (member : u∈st.queue) (normal : u.x ≠ t) :
    Inv E s t (expand next st u) := by
  have path := iv.queueOk.1 u member
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply good_visit (good_after_pop iv.queueOk u)
    exact fun y hy => .snoc path ((enum u.x y).mp hy)
  · intro z hz
    rcases List.mem_cons.mp hz with e|e
    · subst z; exact path
    · exact iv.pastOk z e
  · intro z hz
    rcases List.mem_cons.mp hz with e|e
    · subst z; exact normal
    · exact iv.noGoal z e
  · exact batch_preserves _ _ (known_after_pop iv.queueOk.2.2 member iv.start)
  · intro z hz y hy
    rcases List.mem_cons.mp hz with e|e
    · subst z
      exact batch_new _ _ _ _ _ ((enum u.x y).mpr hy)
    · exact batch_preserves _ _ (known_after_pop iv.queueOk.2.2 member (iv.children z e y hy))

variable {h : X → Nat} {scale C : Nat}

def Pending (h : X → Nat) (scale : Nat) (st : State X) (bound : Nat) :=
  ∃ v, v∈st.queue ∧ score h scale v ≤ scale*bound

theorem witness_pending (adm : Admissible E h scale t) {y : X} {k d : Nat}
    (known : Known st.history st.queue y k) (suffix : Walk E y d t) :
    Witness st.history y k ∨ Pending h scale st (k+d) := by
  rcases known with past|⟨v,hv,hx,hg⟩
  · exact Or.inl past
  · right
    refine ⟨v,hv,?_⟩
    unfold score
    rw [hx,Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_left scale hg) (adm y d suffix)

theorem frontier (iv : Inv E s t st) (adm : Admissible E h scale t)
    {y : X} {k d : Nat} (path : Walk E s k y) (suffix : Walk E y d t) :
    Witness st.history y k ∨ Pending h scale st (k+d) := by
  induction path generalizing d with
  | root => exact witness_pending adm iv.start suffix
  | @snoc k x y _ e ih =>
    rcases ih (Walk.cons e suffix) with ⟨z,hz,hx,hg⟩|w
    · have le : z.g+1 ≤ k+1 := by omega
      have kn := iv.children z hz y (by rw [hx]; exact e)
      have kn' : Known st.history st.queue y (k+1) := by
        rcases kn with ⟨v,hv,ev,m⟩|⟨v,hv,ev,m⟩
        · exact Or.inl ⟨v,hv,ev,Nat.le_trans m le⟩
        · exact Or.inr ⟨v,hv,ev,Nat.le_trans m le⟩
      exact witness_pending adm kn' suffix
    · right
      rw [show k+1+d=k+(d+1) by omega]
      exact w

theorem nonempty (iv : Inv E s t st) (adm : Admissible E h scale t)
    (solution : Walk E s C t) : Pending h scale st C := by
  rcases frontier iv adm solution .root with ⟨z,hz,hx,_⟩|w
  · exact False.elim (iv.noGoal z hz hx)
  · exact w

theorem score_bound (iv : Inv E s t st) (adm : Admissible E h scale t)
    (solution : Walk E s C t) (least : Minimum h scale st.queue u) :
    score h scale u ≤ scale*C := by
  obtain ⟨v,hv,w⟩ := nonempty iv adm solution
  exact Nat.le_trans (least.2 v hv) w

theorem pop_optimal (iv : Inv E s t st) (adm : Admissible E h scale t)
    (positive : 0<scale) (least : Minimum h scale st.queue u) (goal : u.x=t) :
    Exact E s t u.g := by
  have p := iv.queueOk.1 _ least.1
  rw [goal] at p
  refine ⟨p,?_⟩
  intro k path
  have w := score_bound iv adm path least
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_add_right _ _) w) positive

-- 若队首达到真实终止阈值，所有严格低键前缀必已展开。
def Above (h : X → Nat) (scale C : Nat) (q : List (Node X)) :=
  ∀ u, u∈q → scale*C ≤ score h scale u

theorem resolved (stop : Above h scale C st.queue) {x : X} {k : Nat}
    (kn : Known st.history st.queue x k)
    (small : scale*k+h x < scale*C) : Witness st.history x k := by
  rcases kn with p|⟨z,hz,hx,hg⟩
  · exact p
  · have q := stop z hz
    unfold score at q
    rw [hx] at q
    have := Nat.mul_le_mul_left scale hg
    omega

theorem expanded (iv : Inv E s t st) (stop : Above h scale C st.queue)
    {k : Nat} {x : X} (path : Strict E h scale C s k x) :
    Witness st.history x k := by
  induction path with
  | root key => exact resolved stop iv.start (by simpa using key)
  | @snoc k x y _ e key ih =>
    obtain ⟨u,hu,hx,hg⟩ := ih
    have kn := iv.children u hu y (by rw [hx]; exact e)
    have w := Nat.mul_le_mul_left scale (show u.g+1≤k+1 by omega)
    obtain ⟨v,hv,hz,hle⟩ := resolved stop kn (by omega)
    exact ⟨v,hv,hz,by omega⟩

theorem popped_above (iv : Inv E s t st) (lower : ∀ k, Walk E s k t → C≤k)
    (least : Minimum h scale st.queue u) (goal : u.x=t) :
    Above h scale C st.queue := by
  intro v hv
  have p := iv.queueOk.1 _ least.1
  rw [goal] at p
  have w := Nat.mul_le_mul_left scale (lower _ p)
  exact Nat.le_trans (Nat.le_trans w (Nat.le_add_right _ _)) (least.2 v hv)

-- 终止证明的有限计数集合。不要求全图有限，只要有限分支，存在一条可行路。
def children (next : X → List X) : List (Node X) → List (Node X)
  | [] => []
  | u::q => (next u.x).map (fun y => Node.mk y (u.g+1)) ++ children next q

def tickets (next : X → List X) (s : X) : Nat → List (Node X)
  | 0 => [⟨s,0⟩]
  | k+1 => let q := tickets next s k
           q ++ children next q

theorem mem_left {A : Type} {z : A} {l : List A} (h : z∈l) (r : List A) :
    z∈l++r := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    rcases List.mem_cons.mp h with e|e
    · exact List.mem_cons.mpr (Or.inl e)
    · exact List.mem_cons.mpr (Or.inr (ih e))

theorem mem_right {A : Type} {z : A} {r : List A} (l : List A) (h : z∈r) :
    z∈l++r := by
  induction l with
  | nil => exact h
  | cons x l ih => exact List.mem_cons.mpr (Or.inr ih)

theorem child_in {y : X} (hu : u∈q) (hy : y∈next u.x) :
    Node.mk y (u.g+1) ∈ children next q := by
  induction q with
  | nil => contradiction
  | cons a q ih =>
    rcases List.mem_cons.mp hu with eq|h
    · subst a
      exact mem_left ((List.mem_map (f:=fun z => Node.mk z (u.g+1))).mpr ⟨y,hy,rfl⟩)
        (children next q)
    · exact mem_right _ (ih h)

theorem ticket_valid (enum : Enumerates E next) {x : X} {k : Nat}
    (p : Walk E s k x) (lim : k≤C) : Node.mk x k ∈ tickets next s C := by
  induction C generalizing k x with
  | zero =>
    have : k=0 := by omega
    subst k
    cases p
    simp [tickets]
  | succ C ih =>
    cases p with
    | root => exact mem_left (ih .root (by omega)) _
    | snoc p e =>
      have pos := ih p (by omega)
      exact mem_right _ (child_in pos ((enum _ _).mpr e))

-- 每展开一项，就从见证集合中剔除该 (盘,深度) 对。严格重开允许相同盘不同深度。
def unused (past : List (Node X)) : List (Node X) → Nat
  | [] => 0
  | a::q => (if a∈past then 0 else 1) + unused past q

theorem unused_mono (past q : List (Node X)) (u : Node X) :
    unused (u::past) q ≤ unused past q := by
  induction q with
  | nil => exact Nat.le_refl _
  | cons a q ih =>
    simp only [unused,List.mem_cons]
    by_cases h : a∈past
    · simp [h,ih]
    · split <;> omega

theorem unused_shrinks {u : Node X} {q : List (Node X)}
    (fresh : u∉past) (present : u∈q) :
    unused (u::past) q < unused past q := by
  induction q with
  | nil => contradiction
  | cons a q ih =>
    simp only [unused,List.mem_cons]
    rcases List.mem_cons.mp present with eq|eq
    · subst a
      have w := unused_mono past q u
      simp [fresh]
      omega
    · have w := ih eq
      by_cases ha : a∈past
      · simp [ha,w]
      · split <;> omega

def remaining (next : X → List X) (s : X) (C : Nat) (st : State X) :=
  unused st.history (tickets next s C)

theorem consumes (enum : Enumerates E next) (iv : Inv E s t st)
    (adm : Admissible E h scale t) (positive : 0<scale)
    (solution : Walk E s C t) (least : Minimum h scale st.queue u) :
    remaining next s C (expand next st u) < remaining next s C st := by
  have w := score_bound iv adm solution least
  have depth : u.g ≤ C :=
    Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_add_right _ _) w) positive
  have new : u∉st.history :=
    fun hu => iv.queueOk.2.1 u least.1 ⟨u,hu,rfl,Nat.le_refl _⟩
  exact unused_shrinks new (ticket_valid enum (iv.queueOk.1 _ least.1) depth)

-- 允许任意平局决策的每步运行关系。
inductive PrefixRun (next : X → List X) (h : X → Nat) (scale : Nat) (s t : X) :
    Nat → State X → Prop where
  | initRun : PrefixRun next h scale s t 0 (init s)
  | step {n : Nat} {st : State X} {u : Node X}
      (prior : PrefixRun next h scale s t n st)
      (least : Minimum h scale st.queue u) (more : u.x≠t) :
      PrefixRun next h scale s t (n+1) (expand next st u)

theorem run_inv (enum : Enumerates E next) {n : Nat}
    (run : PrefixRun next h scale s t n st) : Inv E s t st := by
  induction run with
  | initRun => exact initial E s t
  | step _ least more ih => exact after_expand enum ih least.1 more

theorem run_bound (enum : Enumerates E next) (adm : Admissible E h scale t)
    (positive : 0<scale) (solution : Walk E s C t) {n : Nat}
    (run : PrefixRun next h scale s t n st) :
    n + remaining next s C st ≤ remaining next s C (init s) := by
  induction run with
  | initRun => simp
  | step prior least _ ih =>
    have := consumes enum (run_inv enum prior) adm positive solution least
    omega

-- 以计步参数执行。给定任意可行上界，上文剩余项个数加一即可保证成功。
def run (next : X → List X) (h : X → Nat) (scale : Nat) (t : X) :
    Nat → State X → Option (State X × Node X)
  | 0, _ => none
  | fuel+1, a =>
    match pick h scale a.queue with
    | none => none
    | some u => if u.x=t then some (a,u) else run next h scale t fuel (expand next a u)

theorem reaches_goal (enum : Enumerates E next) (adm : Admissible E h scale t)
    (positive : 0<scale) (solution : Walk E s C t)
    {fuel n : Nat} (prior : PrefixRun next h scale s t n st)
    (enough : remaining next s C st < fuel) :
    ∃ final u k, run next h scale t fuel st = some (final,u) ∧
      PrefixRun next h scale s t k final ∧ Minimum h scale final.queue u ∧ u.x=t := by
  induction fuel generalizing st n with
  | zero => omega
  | succ fuel ih =>
    have iv := run_inv enum prior
    cases e : pick h scale st.queue with
    | none =>
      have none₀ := pick_empty h scale st.queue e
      obtain ⟨v,hv,_⟩ := nonempty iv adm solution
      rw [none₀] at hv
      contradiction
    | some u =>
      have least := pick_minimum h scale e
      by_cases goal : u.x=t
      · exact ⟨st,u,n,by simp [run,e,goal],prior,least,goal⟩
      · have w := consumes enum iv adm positive solution least
        obtain ⟨final,v,k,result,b,c,d⟩ := ih (.step prior least goal) (by omega)
        exact ⟨final,v,k,by simp [run,e,goal,result],b,c,d⟩

-- 同一结论覆盖任意平局处理的完整结束记录。
theorem correct_any_tie (enum : Enumerates E next) (adm : Admissible E h scale t)
    (positive : 0<scale) (lower : ∀ k, Walk E s k t → C≤k)
    {n : Nat} (done : PrefixRun next h scale s t n st)
    (least : Minimum h scale st.queue u) (goal : u.x=t) :
    Exact E s t u.g ∧
    ∀ k x, Strict E h scale C s k x → Witness st.history x k := by
  have iv := run_inv enum done
  exact ⟨pop_optimal iv adm positive least goal,fun _ _ p =>
    expanded iv (popped_above iv lower least goal) p⟩

theorem solve (enum : Enumerates E next) (adm : Admissible E h scale t)
    (positive : 0<scale) {D : Nat} (solution : Walk E s D t)
    (lower : ∀ k, Walk E s k t → C≤k) :
    ∃ final u, run next h scale t (remaining next s D (init s)+1) (init s) = some (final,u) ∧
      Exact E s t u.g ∧
      ∀ k x, Strict E h scale C s k x → Witness final.history x k := by
  obtain ⟨final,u,_,result,done,least,goal⟩ :=
    reaches_goal enum adm positive solution (PrefixRun.initRun) (Nat.lt_succ_self _)
  exact ⟨final,u,result,correct_any_tie enum adm positive lower done least goal⟩

-- 若允许用已知可行路长 D 提前停，当队首不低于 scale*D 时也成立。
theorem incumbent (enum : Enumerates E next) (adm : Admissible E h scale t)
    (positive : 0<scale) {D : Nat} (solution : Walk E s D t)
    {n : Nat} (done : PrefixRun next h scale s t n st)
    (stop : Above h scale D st.queue) :
    Exact E s t D ∧
    ∀ k x, Strict E h scale D s k x → Witness st.history x k := by
  have iv := run_inv enum done
  refine ⟨⟨solution,?_⟩,fun _ _ p => expanded iv stop p⟩
  intro k w
  obtain ⟨u,hu,key⟩ := nonempty iv adm w
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans (stop u hu) key) positive

#print axioms run_bound
#print axioms correct_any_tie
#print axioms solve
#print axioms incumbent
end AStar
end OptimalSearch
