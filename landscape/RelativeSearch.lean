/-
SPDX-License-Identifier: MIT
按真距离的固定比例打折。即使取允许的最强一致估价，也必须展开所有标记点。
使用一般单位图，只在全局一致性引理使用可逆性。没有假定中途前缀已经便宜。
-/
import BeltChecks
namespace OptimalSearch.Relative
set_option maxHeartbeats 1000000
variable {X : Type} {E : X → X → Prop} {s t x y : X}
  {N n A B D K scale g h : Nat} {H : X → Nat}

def Cap (E : X → X → Prop) (t : X) (n K scale : Nat) (H : X → Nat) :=
  ∀ x k, Walk E x k t → n*H x ≤ scale*((n-K)*k)

theorem pos_n (large : (A+1)*B≤n) (nb : 0<B) : 0<n :=
  Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos _) nb) large

theorem admissible (positive : 0<n) (cap : Cap E t n K scale H) :
    Admissible E H scale t := by
  intro x k walk
  have bound := Nat.le_trans (cap x k walk) (Nat.mul_le_mul_left scale
    (Nat.mul_le_mul_right k (Nat.sub_le n K)))
  rw [Nat.mul_left_comm scale n] at bound
  exact Nat.le_of_mul_le_mul_left bound positive

-- 长后段贡献的折扣严格大于整条绕行的额外开销。
theorem gap (large : (A+1)*B≤n) (nb : 0<B)
    (short : g+h≤D+A*(n*n)) (long : n*n*n≤B*h) :
    n*g+(n-(A+1)*B)*h < n*D := by
  have hn := pos_n large nb
  have cube := Nat.mul_pos (Nat.mul_pos hn hn) hn
  have saving := Nat.mul_le_mul_left (A+1) long
  rw [Nat.succ_mul,←Nat.mul_assoc (A+1)] at saving
  have deficit := Nat.mul_le_mul_left n short
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm n A,Nat.mul_comm n (n*n)] at deficit
  have split := congrArg (fun z => z*h) (Nat.sub_add_cancel large)
  dsimp only at split
  rw [Nat.add_mul] at split
  omega

theorem priced (positive : 0<scale) (cap : Cap E t n K scale H) (suffix : Walk E x h t)
    (cheap : n*g+(n-K)*h < n*D) : scale*g + H x < scale*D := by
  have actual := cap x h suffix
  have scaled := Nat.mul_lt_mul_of_pos_left cheap positive
  rw [Nat.mul_add,Nat.mul_left_comm scale n,Nat.mul_left_comm scale n D] at scaled
  apply Nat.lt_of_mul_lt_mul_left (a:=n)
  rw [Nat.mul_add]
  omega

theorem all_prefixes (positive : 0<scale) (cap : Cap E t n K scale H)
    (pre : Walk E s g x) (suffix : Walk E x h t) (cheap : n*g+(n-K)*h < n*D) :
    Strict E H scale D s g x := by
  induction pre generalizing h with
  | root =>
    apply Strict.root
    simpa only [Nat.mul_zero,Nat.zero_add] using priced positive cap suffix cheap
  | @snoc g v w _ e ih =>
    have before : n*g+(n-K)*(h+1) < n*D := by
      rw [Nat.mul_succ] at cheap
      rw [Nat.mul_succ]
      omega
    exact .snoc (ih (Walk.cons e suffix) before) e (priced positive cap suffix cheap)

-- 在不可达分量上约定最短距离为零。对求解和验优只会访问可达分量。
noncomputable def distance (E : X → X → Prop) (t x : X) :=
  minimum (fun k => Walk E x k t)

noncomputable def top (E : X → X → Prop) (t : X) (n K : Nat) (x : X) :=
  (n-K)*distance E t x

theorem distance_exact (sol : Walk E x h t) : Exact E x t (distance E t x) :=
  minimum_spec (P:=fun k => Walk E x k t) ⟨h,sol⟩

theorem top_cap (E : X → X → Prop) (t : X) (n K : Nat) :
    Cap E t n K n (top E t n K) := by
  intro v k walk
  exact Nat.mul_le_mul_left n (Nat.mul_le_mul_left (n-K) ((distance_exact walk).2 k walk))

theorem top_admissible (E : X → X → Prop) (t : X) (n K : Nat) :
    Admissible E (top E t n K) n t := by
  intro v k walk
  exact Nat.mul_le_mul (Nat.sub_le n K) ((distance_exact walk).2 k walk)

theorem top_value (opt : Exact E x t h) (n K : Nat) : top E t n K x = (n-K)*h := by
  have exactD := distance_exact opt.1
  have eq := Nat.le_antisymm (exactD.2 _ opt.1) (opt.2 _ exactD.1)
  unfold top
  rw [eq]

theorem top_zero (E : X → X → Prop) (t : X) (n K : Nat) : top E t n K t = 0 := by
  have solved : Exact E t t 0 := ⟨.root,fun _ _ => Nat.zero_le _⟩
  rw [top_value solved,Nat.mul_zero]

theorem top_maximal (cap : Cap E t n K scale H) (sol : Walk E x h t) :
    n*H x ≤ scale*top E t n K x := cap x _ (distance_exact sol).1

theorem top_lip (n K : Nat) (edge : E x y) (sol : Walk E y h t) :
    top E t n K x ≤ top E t n K y + (n-K) := by
  have via := Walk.cons edge (distance_exact sol).1
  have d := (distance_exact via).2 _ via
  have result := Nat.mul_le_mul_left (n-K) d
  rw [Nat.mul_succ] at result
  exact result

theorem top_consistent (reverse : ∀ ⦃x y⦄, E x y → E y x) (t : X) (n K : Nat) :
    ∀ ⦃x y⦄, E x y → top E t n K x ≤ top E t n K y + n := by
  intro x y edge
  by_cases reaches : ∃ k, Walk E x k t
  · obtain ⟨_,p⟩ := reaches
    have := top_lip n K edge (Walk.cons (reverse edge) p)
    omega
  · have zero : distance E t x = 0 := by
      unfold distance minimum
      exact dif_neg reaches
    rw [top,zero,Nat.mul_zero]
    exact Nat.zero_le _

variable [DecidableEq X]

-- 从任意一族完整严格路径直接接入实际搜索和给定候选长度的检验程序。
theorem via_strict (many : 0<N) (low : ∀ k, Walk E s k t → D≤k)
    (out : Fin N → X) (inj : ∀ i j, out i=out j → i=j)
    (paths : ∀ i, ∃ g, Strict E H scale D s g (out i))
    (sol : ∃ k, Walk E s k t) (positive : 0<scale) (adm : Admissible E H scale t)
    (next : X → List X) (enum : Enumerates E next) (prune : Bool) :
    EveryRun E next H scale s t prune N ∧
    (∃ d, Exact E s t d) ∧
    (∀ d, Exact E s t d → VerifyRuns next H scale s t d prune N) := by
  obtain ⟨_,sol⟩ := sol
  obtain ⟨_,path⟩ := paths ⟨0,many⟩
  have hard := every_run enum adm positive sol low path.first prune out inj
    paths (Belt.indices N) (Belt.index_fresh N)
  rw [Belt.index_size] at hard
  refine ⟨hard,exists_exact sol,?_⟩
  intro d opt
  have positiveD : 0<d := by
    have bound := Nat.mul_le_mul_left scale (low d opt.1)
    have := path.first
    by_cases e : d=0
    · rw [e,Nat.mul_zero] at bound; omega
    · omega
  have checks := every_verify enum adm positive positiveD opt (low d opt.1)
    prune out inj paths (Belt.indices N) (Belt.index_fresh N)
  rwa [Belt.index_size] at checks

theorem all_semantics (large : (A+1)*B≤n) (nb : 0<B) (many : 0<N)
    (low : ∀ k, Walk E s k t → D≤k) (out : Fin N → X) (inj : ∀ i j, out i=out j → i=j)
    (paths : ∀ i, ∃ g h, Walk E s g (out i) ∧ Walk E (out i) h t ∧
      g+h≤D+A*(n*n) ∧ n*n*n≤B*h)
    (positive : 0<scale)
    (cap : ∀ x k, Walk E x k t → n*H x ≤ scale*((n-(A+1)*B)*k))
    (next : X → List X) (enum : Enumerates E next) (prune : Bool) :
    EveryRun E next H scale s t prune N ∧
    (∃ d, Exact E s t d) ∧
    (∀ d, Exact E s t d → VerifyRuns next H scale s t d prune N) := by
  obtain ⟨_,_,a,b,_,_⟩ := paths ⟨0,many⟩
  have allowed : Cap E t n ((A+1)*B) scale H := cap
  refine via_strict many low out inj ?_ ⟨_,a.join b⟩ positive
    (admissible (pos_n large nb) allowed) next enum prune
  intro i
  obtain ⟨g,h,pre,suffix,short,long⟩ := paths i
  exact ⟨g,all_prefixes positive allowed pre suffix (gap large nb short long)⟩

theorem top_semantics (large : (A+1)*B≤n) (nb : 0<B) (many : 0<N)
    (low : ∀ k, Walk E s k t → D≤k) (out : Fin N → X) (inj : ∀ i j, out i=out j → i=j)
    (paths : ∀ i, ∃ g h, Walk E s g (out i) ∧ Walk E (out i) h t ∧
      g+h≤D+A*(n*n) ∧ n*n*n≤B*h)
    (next : X → List X) (enum : Enumerates E next) (prune : Bool) :
    EveryRun E next (top E t n ((A+1)*B)) n s t prune N ∧
    (∃ d, Exact E s t d) ∧
    (∀ d, Exact E s t d → VerifyRuns next (top E t n ((A+1)*B)) n s t d prune N) :=
  all_semantics large nb many low out inj paths (pos_n large nb) (top_cap _ _ _ _)
    next enum prune

#print axioms gap
#print axioms all_prefixes
#print axioms top_consistent
#print axioms top_value
#print axioms top_maximal
#print axioms all_semantics
#print axioms top_semantics
end OptimalSearch.Relative
