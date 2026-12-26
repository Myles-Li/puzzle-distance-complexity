/-
SPDX-License-Identifier: MIT
所有绕远的解至少多花 r 步。各点估价低估严格小于 r 步，且最短路上非目标均严格低估。
于是常规 A* 在弹出目标前恰好各展开一次最短路区间的每个非目标。
这里的结论同时适用于用最短路作上界、检查最小键已达上界的验优。
-/
import GeoStrict
import TieExact
open OptimalSearch OptimalSearch.AStar.Tie
namespace Geo.Near
set_option maxHeartbeats 1250000
variable {X : Type} {E : X → X → Prop} {s t x y : X} {next : X → List X}
  {H : X → Nat} {D L a b k r : Nat}

def Gap (E : X → X → Prop) (s t : X) (D r : Nat) :=
  ∀ k, Walk E s k t → k=D ∨ D+r≤k

def Close (E : X → X → Prop) (s t : X) (H : X → Nat) (L r : Nat) :=
  ∀ x a b, Walk E s a x → Exact E x t b → L*b < H x + L*r

theorem fitted (ret : Returns E s t) (skip : Gap E s t D r) (near : Close E s t H L r)
    (w : Walk E s a x) (key : L*a+H x≤L*D) :
    ∃ b, Walk E x b t ∧ a+b=D := by
  obtain ⟨_,p⟩ := ret _ _ w
  obtain ⟨b,opt⟩ := exists_exact p
  refine ⟨b,opt.1,?_⟩
  rcases skip _ (w.join opt.1) with yes|late
  · exact yes
  have low := Nat.mul_le_mul_left L late
  rw [Nat.mul_add,Nat.mul_add] at low
  have strict := near _ _ _ w opt
  omega

theorem close_one (E : X → X → Prop) (s t : X) (pos : 1<L*r) :
    Close E s t (tight E t L) L r := by
  intro x _ d _ opt
  unfold tight minusOne
  rw [distance_value opt]
  omega

open OptimalSearch.AStar
variable [DecidableEq X] {st : State X} {v : Node X}

theorem exact_prefix (enum : Enumerates E next) (ret : Returns E s t)
    (opt : Exact E s t D) (skip : Gap E s t D r) (near : Close E s t H L r)
    (adm : Admissible E H L t)
    (path : PrefixRun next H L s t k st) :
    PrefixRun next (exactH E t L) L s t k st := by
  induction path with
  | initRun => exact .initRun
  | @step _ st u prior least more ih =>
    have iv := run_inv enum prior
    have w := iv.queueOk.1 _ least.1
    have fit : OptimalNode E s t D u :=
      ⟨w,fitted ret skip near w (score_bound iv adm opt.1 least)⟩
    refine .step ih ⟨least.1,?_⟩ more
    intro v hv
    rw [fit.key opt,key_exact]
    have p := iv.queueOk.1 _ hv
    obtain ⟨_,q⟩ := ret _ _ p
    exact Nat.mul_le_mul_left _ (opt.2 _ (p.join (Relative.distance_exact q).1))

theorem all_once (enum : Enumerates E next) (ret : Returns E s t)
    (opt : Exact E s t D) (pos : 0<L) (skip : Gap E s t D r)
    (near : Close E s t H L r) (adm : Admissible E H L t) (low : Along E s t H L D)
    (path : PrefixRun next H L s t k st) (stop : Above H L D st.queue) :
    Distinct (st.history.map Node.x) ∧
    ∀ x, x∈st.history.map Node.x ↔ Between E s t D x ∧ x≠t := by
  have pre := exact_prefix enum ret opt skip near adm path
  have iv := run_inv enum path
  refine ⟨past_no_repeat enum ret opt pos pre,?_⟩
  intro x
  constructor
  · intro m
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp m
    obtain ⟨a,b,q,d⟩ := past_interval enum ret opt pos pre v hv
    exact ⟨⟨v.g,b,a,q,d⟩,iv.noGoal _ hv⟩
  rintro ⟨⟨a,b,w,q,eq⟩,ne⟩
  have long : 0<b := by
    cases q with
    | root => exact False.elim (ne rfl)
    | snoc => omega
  obtain ⟨v,hv,same,_⟩ := expanded iv stop (low.path w q eq long)
  exact List.mem_map.mpr ⟨v,hv,same⟩

#print axioms all_once
end Geo.Near

