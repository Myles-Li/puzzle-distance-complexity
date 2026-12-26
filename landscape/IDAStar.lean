/-
SPDX-License-Identifier: MIT
IDA* 的深度优先遍历、最小超限值、轮次推进和最后失败迭代。
保留实际展开记录。可选择仅按当前路径消环，或保留所有环。
-/
import Search
set_option maxHeartbeats 750000
set_option maxRecDepth 4096
namespace OptimalSearch
namespace IDAStar
variable {X : Type}

structure Frame (X : Type) where
  x : X
  g : Nat
  past : List X

def root (s : X) : Frame X := ⟨s,0,[]⟩
def child (u : Frame X) (y : X) : Frame X := ⟨y,u.g+1,u.x::u.past⟩
def key (h : X → Nat) (scale : Nat) (u : Frame X) := scale*u.g+h u.x

def sons [DecidableEq X] (next : X → List X) (prune : Bool) (u : Frame X) :=
  ((next u.x).filter (fun y => decide (prune=true → y∉u.x::u.past))).map (child u)

-- 单次遍历返回目标帧，或最小超限值。none 在失败时表示不存在超限项。
inductive Result (X : Type) where
  | solved : Frame X → List (Frame X) → Result X
  | failed : Option Nat → List (Frame X) → Result X

def lower : Option Nat → Option Nat → Option Nat
  | none, b => b
  | a, none => a
  | some x, some y => some (min x y)

def prepend (l : List (Frame X)) : Result X → Result X
  | .solved u r => .solved u (l++r)
  | .failed b r => .failed b (l++r)

-- 左侧失败时才访问下一棵子树。
def merge (a : Option Nat) (l : List (Frame X)) : Result X → Result X
  | .solved u r => .solved u (l++r)
  | .failed b r => .failed (lower a b) (l++r)

def forest (visit : Frame X → Result X) : List (Frame X) → Result X
  | [] => .failed none []
  | u::us => match visit u with
    | .solved goal l => .solved goal l
    | .failed a l => merge a l (forest visit us)

-- 最深会到达根以下 T+1 层。最后一层必超限，由 visit_spec 的计数证明。
def visit [DecidableEq X] (next : X → List X) (h : X → Nat) (scale T : Nat)
    (t : X) (prune : Bool) : Nat → Frame X → Result X
  | 0, u => .failed (some (key h scale u)) []
  | fuel+1, u =>
    if T < key h scale u then .failed (some (key h scale u)) []
    else if u.x=t then .solved u []
    else prepend [u] (forest (visit next h scale T t prune fuel) (sons next prune u))

def trial [DecidableEq X] (next : X → List X) (h : X → Nat) (scale : Nat)
    (s t : X) (prune : Bool) (T : Nat) : Result X :=
  visit next h scale T t prune (T+1) (root s)

-- 形式化比较：未超限的有限值严格小于上限。none 是正无穷。
def Below (x : Nat) (a : Option Nat) := ∀ k, a=some k → x<k
theorem below_lower {x : Nat} {a b : Option Nat} :
    Below x (lower a b) ↔ Below x a ∧ Below x b := by
  cases a <;> cases b <;> simp [lower,Below] <;> omega

theorem mem_both {A : Type} (x : A) (l r : List A) :
    x∈l++r ↔ x∈l ∨ x∈r := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change x∈a::(l++r) ↔ _
    simp only [List.mem_cons,ih,or_assoc]

variable [DecidableEq X]
variable {E : X → X → Prop} {s t : X} {next : X → List X}
variable {h : X → Nat} {scale T : Nat} {prune : Bool}

-- 下面是遍历结束后要证明的性质，非算法输入。
structure Failure (next : X → List X) (h : X → Nat) (scale T : Nat)
    (t : X) (prune : Bool) (roots : List (Frame X))
    (cut : Option Nat) (log : List (Frame X)) : Prop where
  greater : Below T cut
  rootsDone : ∀ u, u∈roots → Below (key h scale u) cut → u∈log
  normal : ∀ u, u∈log → u.x≠t ∧ key h scale u ≤ T
  childrenDone : ∀ u, u∈log → ∀ v, v∈sons next prune u →
    Below (key h scale v) cut → v∈log

def Spec (E : X → X → Prop) (next : X → List X) (h : X → Nat) (scale T : Nat)
    (s t : X) (prune : Bool) (roots : List (Frame X)) : Result X → Prop
  | .solved u _ => u.x=t ∧ Walk E s u.g t ∧ scale*u.g≤T
  | .failed a l => Failure next h scale T t prune roots a l

theorem merge_ok {u : Frame X} {us l r : List (Frame X)} {a b : Option Nat}
    (x : Failure next h scale T t prune [u] a l)
    (y : Failure next h scale T t prune us b r) :
    Failure next h scale T t prune (u::us) (lower a b) (l++r) := by
  refine ⟨below_lower.mpr ⟨x.greater,y.greater⟩,?_,?_,?_⟩
  · intro v hv keyv
    obtain ⟨a,b⟩ := below_lower.mp keyv
    apply (mem_both _ _ _).mpr
    rcases List.mem_cons.mp hv with e|e
    · exact Or.inl (x.rootsDone _ (by simp [e]) a)
    · exact Or.inr (y.rootsDone _ e b)
  · intro v hv
    rcases (mem_both _ _ _).mp hv with z|z
    · exact x.normal v z
    · exact y.normal v z
  · intro v hv w hw keyw
    obtain ⟨a,b⟩ := below_lower.mp keyw
    apply (mem_both _ _ _).mpr
    rcases (mem_both _ _ _).mp hv with z|z
    · exact Or.inl (x.childrenDone v z w hw a)
    · exact Or.inr (y.childrenDone v z w hw b)

theorem forest_ok {f : Frame X → Result X} {l : List (Frame X)}
    (spec : ∀ u, u∈l → Spec E next h scale T s t prune [u] (f u)) :
    Spec E next h scale T s t prune l (forest f l) := by
  induction l with
  | nil =>
    change Failure next h scale T t prune [] none []
    exact ⟨by simp [Below],by simp,by simp,by simp⟩
  | cons u us ih =>
    have left := spec u (by simp)
    have right := ih (fun x hx => spec x (by simp [hx]))
    cases e : f u with
    | solved goal l =>
      rw [e] at left
      simp only [forest,e]
      exact left
    | failed a l =>
      rw [e] at left
      simp only [forest,e]
      cases t₁ : forest f us with
      | solved z r =>
        rw [t₁] at right
        exact right
      | failed b r =>
        rw [t₁] at right
        exact merge_ok left right

theorem insert_ok {u : Frame X} {a l}
    (limit : key h scale u ≤ T) (non : u.x≠t)
    (ok : Failure next h scale T t prune (sons next prune u) a l) :
    Failure next h scale T t prune [u] a (u::l) := by
  refine ⟨ok.greater,?_,?_,?_⟩
  · intro z hz _
    simp at hz
    simp [hz]
  · intro z hz
    rcases List.mem_cons.mp hz with e|e
    · subst z; exact ⟨non,limit⟩
    · exact ok.normal z e
  · intro z hz v hv keyv
    apply List.mem_cons.mpr
    right
    rcases List.mem_cons.mp hz with e|e
    · subst z; exact ok.rootsDone _ hv keyv
    · exact ok.childrenDone z e v hv keyv

theorem cut_ok {u : Frame X} (over : T<key h scale u) :
    Failure next h scale T t prune [u] (some (key h scale u)) [] := by
  refine ⟨by simpa [Below] using over,?_,by simp,by simp⟩
  intro x hx keyx
  simp at hx
  subst x
  have := keyx _ rfl
  omega

theorem visit_spec (enum : Enumerates E next) (positive : 0<scale)
    (h : X → Nat) (t : X) (prune : Bool) {fuel : Nat} {u : Frame X}
    (path : Walk E s u.g u.x) (enough : T<u.g+fuel) :
    Spec E next h scale T s t prune [u] (visit next h scale T t prune fuel u) := by
  induction fuel generalizing u with
  | zero =>
    have low : u.g ≤ scale*u.g := by
      simpa using Nat.mul_le_mul_right u.g positive
    have over : T < key h scale u := by unfold key; omega
    exact cut_ok over
  | succ fuel ih =>
    rw [visit]
    by_cases over : T < key h scale u
    · rw [if_pos over]; exact cut_ok over
    rw [if_neg over]
    by_cases win : u.x=t
    · rw [if_pos win]
      rw [win] at path
      unfold key at over
      exact ⟨win,path,by omega⟩
    rw [if_neg win]
    have loc : Spec E next h scale T s t prune (sons next prune u)
        (forest (visit next h scale T t prune fuel) (sons next prune u)) := by
      apply forest_ok
      intro v hv
      obtain ⟨y,hy,eq⟩ := List.mem_map.mp hv
      subst v
      have step : E u.x y := (enum _ _).mp (List.mem_filter.mp hy).1
      exact ih (.snoc path step) (by simp only [child]; omega)
    cases e : forest (visit next h scale T t prune fuel) (sons next prune u) with
    | solved z l =>
      rw [e] at loc
      exact loc
    | failed a l =>
      rw [e] at loc
      exact insert_ok (by omega) win loc

theorem trial_spec (enum : Enumerates E next) (positive : 0<scale)
    (h : X → Nat) (s t : X) (prune : Bool) (T : Nat) :
    Spec E next h scale T s t prune [root s] (trial next h scale s t prune T) :=
  visit_spec enum positive h t prune (u:=root s) .root (by simp [root])

-- 当前路径若有环，删除环不增加保留前缀的长度。
inductive Simple (E : X → X → Prop) (h : X → Nat) (scale L : Nat) (s : X) :
    Frame X → Prop where
  | start (key : h s < L) : Simple E h scale L s (root s)
  | step {u : Frame X} {y : X} (p : Simple E h scale L s u) (e : E u.x y)
      (fresh : y∉u.x::u.past) (small : key h scale (child u y)<L) :
      Simple E h scale L s (child u y)

variable {L C k : Nat} {x y : X} {u : Frame X}

theorem ancestor (p : Simple E h scale L s u) (seen : y∈u.x::u.past) :
    ∃ v, Simple E h scale L s v ∧ v.x=y ∧ v.g≤u.g := by
  induction p with
  | start key =>
    simp [root] at seen
    exact ⟨root s,.start key,seen.symm,Nat.le_refl _⟩
  | @step z w p e fresh small ih =>
    rcases List.mem_cons.mp seen with eq|old
    · exact ⟨child z w,.step p e fresh small,eq.symm,Nat.le_refl _⟩
    obtain ⟨v,path,state,hg⟩ := ih old
    exact ⟨v,path,state,Nat.le_trans hg (Nat.le_succ _)⟩

def Reached (E : X → X → Prop) (h : X → Nat) (scale L : Nat)
    (s : X) (k : Nat) (x : X) :=
  ∃ u, Simple E h scale L s u ∧ u.x=x ∧ u.g≤k

theorem extend (prior : Reached E h scale L s k x) (e : E x y)
    (bound : scale*(k+1)+h y<L) : Reached E h scale L s (k+1) y := by
  obtain ⟨u,p,hx,hg⟩ := prior
  by_cases cyc : y∈u.x::u.past
  · obtain ⟨v,q,eq,w⟩ := ancestor p cyc
    exact ⟨v,q,eq,by omega⟩
  · have w := Nat.mul_le_mul_left scale (show u.g+1≤k+1 by omega)
    exact ⟨child u y,.step p (by rw [hx]; exact e) cyc (by simp only [key,child]; omega),
      rfl,by simp only [child]; omega⟩

theorem simple_strict (p : Strict E h scale C s k x) :
    Reached E h scale (scale*C) s k x := by
  induction p with
  | root small => exact ⟨root s,.start small,rfl,Nat.le_refl _⟩
  | snoc _ e small ih => exact extend ih e small

theorem simple_solution (adm : Admissible E h scale t) {d : Nat}
    (path : Walk E s k x) (suffix : Walk E x d t) (bound : scale*(k+d)<L) :
    Reached E h scale L s k x := by
  induction path generalizing d with
  | root =>
    have a := adm _ _ suffix
    rw [Nat.zero_add] at bound
    exact ⟨root s,.start (by omega),rfl,Nat.le_refl _⟩
  | @snoc k x y _ e ih =>
    have prefixBound : scale*(k+(d+1))<L := by
      rw [show k+(d+1)=k+1+d by omega]
      exact bound
    have a := adm y d suffix
    rw [Nat.mul_add] at bound
    exact extend (ih (Walk.cons e suffix) prefixBound) e (by omega)

variable {limit : Option Nat} {log : List (Frame X)}

theorem failure_has (bad : Failure next h scale T t prune [root s] limit log)
    (enum : Enumerates E next) (bound : ∀ j, limit=some j → L≤j)
    (p : Simple E h scale L s u) : u∈log := by
  induction p with
  | start small =>
    apply bad.rootsDone _ (by simp)
    intro j hj
    have := bound j hj
    simp only [key,root,Nat.mul_zero,Nat.zero_add]
    omega
  | @step u y _ e fresh small ih =>
    apply bad.childrenDone _ ih
    · apply List.mem_map.mpr
      exact ⟨y,List.mem_filter.mpr ⟨(enum _ _).mpr e,decide_eq_true (fun _ => fresh)⟩,rfl⟩
    · intro j hj
      have := bound j hj
      omega

def Witness (l : List (Frame X)) (x : X) (k : Nat) :=
  ∃ u, u∈l ∧ u.x=x ∧ u.g≤k

theorem failed_expands (enum : Enumerates E next) (positive : 0<scale)
    (bad : trial next h scale s t prune T = .failed limit log)
    (bound : ∀ j, limit=some j → scale*C≤j) (p : Strict E h scale C s k x) :
    Witness log x k := by
  have inv := trial_spec enum positive h s t prune T
  rw [bad] at inv
  obtain ⟨v,simple,eq,hg⟩ := simple_strict p
  exact ⟨v,failure_has inv enum bound simple,eq,hg⟩

theorem advances (enum : Enumerates E next) (adm : Admissible E h scale t)
    (positive : 0<scale) {D : Nat} (solution : Walk E s D t)
    (bad : trial next h scale s t prune T = .failed limit log) :
    ∃ j, limit=some j ∧ T<j ∧ j≤scale*D := by
  have inv := trial_spec enum positive h s t prune T
  rw [bad] at inv
  change Failure next h scale T t prune [root s] limit log at inv
  have notAll : ¬ (∀ j, limit=some j → scale*D+1≤j) := by
    intro bound
    obtain ⟨v,simple,eq,_⟩ := simple_solution adm solution .root (L:=scale*D+1) (by simp)
    exact (inv.normal _ (failure_has inv enum bound simple)).1 eq
  cases e : limit with
  | none =>
    exact False.elim (notAll (by simp [e]))
  | some j =>
    refine ⟨j,rfl,inv.greater j e,?_⟩
    simp [e] at notAll
    omega

structure FailedRound (X : Type) where
  threshold : Nat
  log : List (Frame X)

structure Answer (X : Type) where
  goal : Frame X
  threshold : Nat
  last : Option (FailedRound X)
  finalLog : List (Frame X)

-- 每轮从根重搜，只按最小超限值更新。
def iterate (next : X → List X) (h : X → Nat) (scale : Nat) (s t : X) (prune : Bool) :
    Nat → Nat → Option (FailedRound X) → Option (Answer X)
  | 0, _, _ => none
  | fuel+1, T, prior =>
    match trial next h scale s t prune T with
    | .solved u l => some ⟨u,T,prior,l⟩
    | .failed none _ => none
    | .failed (some j) l =>
      iterate next h scale s t prune fuel j (some ⟨T,l⟩)

def Previously (next : X → List X) (h : X → Nat) (scale : Nat)
    (s t : X) (prune : Bool) (T : Nat) : Option (FailedRound X) → Prop
  | none => T=h s
  | some r => trial next h scale s t prune r.threshold = .failed (some T) r.log

def ValidBound (E : X → X → Prop) (scale : Nat) (s t : X) (T : Nat) :=
  ∀ d, Walk E s d t → T≤scale*d

theorem higher (enum : Enumerates E next) (adm : Admissible E h scale t)
    (positive : 0<scale) {j : Nat}
    (bad : trial next h scale s t prune T = .failed (some j) log) :
    ValidBound E scale s t j := by
  intro d solution
  obtain ⟨z,hz,_,w⟩ := advances enum adm positive solution bad
  have eq := Option.some.inj hz
  exact eq.symm ▸ w

theorem finish (enum : Enumerates E next) (adm : Admissible E h scale t)
    (positive : 0<scale) {D : Nat} (solution : Walk E s D t)
    {fuel : Nat} {prior : Option (FailedRound X)}
    (previous : Previously next h scale s t prune T prior)
    (valid : ValidBound E scale s t T)
    (enough : scale*D<T+fuel) :
    ∃ r, iterate next h scale s t prune fuel T prior = some r ∧
      Previously next h scale s t prune r.threshold r.last ∧
      r.goal.x=t ∧ r.threshold=scale*r.goal.g ∧ Exact E s t r.goal.g := by
  induction fuel generalizing T prior with
  | zero => have := valid _ solution; omega
  | succ fuel ih =>
    cases e : trial next h scale s t prune T with
    | solved v l =>
      have spec := trial_spec enum positive h s t prune T
      rw [e] at spec
      obtain ⟨win,path,below⟩ := spec
      have w := valid _ path
      have eq : T=scale*v.g := by omega
      refine ⟨⟨v,T,prior,l⟩,by simp [iterate,e],previous,win,eq,⟨path,?_⟩⟩
      intro d p
      exact Nat.le_of_mul_le_mul_left (eq ▸ valid _ p) positive
    | failed cut l =>
      obtain ⟨j,eq,up,_⟩ := advances enum adm positive solution e
      subst cut
      rw [iterate,e]
      exact ih e (higher enum adm positive e) (by omega)

def run (next : X → List X) (h : X → Nat) (scale : Nat) (s t : X) (prune : Bool)
    (fuel : Nat) := iterate next h scale s t prune fuel (h s) none

theorem solve (enum : Enumerates E next) (adm : Admissible E h scale t)
    (positive : 0<scale) {D : Nat} (solution : Walk E s D t) (prune : Bool) :
    ∃ r, run next h scale s t prune (scale*D+1) = some r ∧
      Previously next h scale s t prune r.threshold r.last ∧
      r.goal.x=t ∧ r.threshold=scale*r.goal.g ∧ Exact E s t r.goal.g :=
  finish enum adm positive solution (prior:=none) (T:=h s) rfl
    (fun _ w => adm s _ w) (by omega)

-- 若至少根的键严格低于下界，就确实存在最后失败轮。它覆盖全部严格低键路径终点。
theorem last_failed (enum : Enumerates E next) (adm : Admissible E h scale t)
    (positive : 0<scale) {D : Nat} (solution : Walk E s D t)
    (lower : ∀ j, Walk E s j t → C≤j) (first : h s < scale*C) (prune : Bool) :
    ∃ r a, run next h scale s t prune (scale*D+1) = some r ∧
      r.last=some a ∧ r.goal.x=t ∧ r.threshold=scale*r.goal.g ∧ Exact E s t r.goal.g ∧
      trial next h scale s t prune a.threshold = .failed (some r.threshold) a.log ∧
      a.threshold<r.threshold ∧
      ∀ k x, Strict E h scale C s k x → Witness a.log x k := by
  obtain ⟨r,res,prior,win,eq,optimal⟩ := solve enum adm positive solution prune
  have lim : scale*C≤r.threshold := eq.symm ▸
    Nat.mul_le_mul_left scale (lower _ optimal.1)
  cases e : r.last with
  | none =>
    rw [e] at prior
    change r.threshold=h s at prior
    omega
  | some a =>
    rw [e] at prior
    change trial next h scale s t prune a.threshold = .failed (some r.threshold) a.log at prior
    obtain ⟨j,ej,up,_⟩ := advances enum adm positive solution prior
    have he := Option.some.inj ej
    subst j
    refine ⟨r,a,res,e,win,eq,optimal,prior,up,?_⟩
    intro k x path
    apply failed_expands enum positive prior _ path
    intro j ej
    rw [← Option.some.inj ej]
    exact lim

#print axioms visit_spec
#print axioms simple_strict
#print axioms advances
#print axioms solve
#print axioms last_failed
end IDAStar
end OptimalSearch
