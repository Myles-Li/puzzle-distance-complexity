/-
SPDX-License-Identifier: MIT
一次最后失败的 IDA* 搜索记录的完整路径恰为可延长成最短解的所有真前缀。
哪怕启用沿途消环，任何这种前缀都会保留。
-/
import TraceUnique
open OptimalSearch OptimalSearch.AStar.Tie
namespace Geo.Near
set_option maxHeartbeats 1250000
variable {X : Type} {E : X → X → Prop} {s t x y : X} {next : X → List X}
  {H : X → Nat} {D L a b k r : Nat}
open OptimalSearch.IDAStar OptimalSearch.IDAStar.Perfect
variable {prune : Bool} {u v : Frame X} {log : List (Frame X)} {T : Nat}

inductive Linked (E : X → X → Prop) (s : X) : Frame X → Prop where
  | start : Linked E s (root s)
  | step {u y} (prior : Linked E s u) (e : E u.x y) : Linked E s (child u y)

theorem Linked.good (p : Linked E s u) : Good E s u := by
  induction p with
  | start => exact ⟨.root,fun _ h => by cases h⟩
  | step _ e ih => exact ih.child_ok e

def ProperPrefix (E : X → X → Prop) (s t : X) (D : Nat) (u : Frame X) :=
  Linked E s u ∧ ∃ b, Walk E u.x b t ∧ u.g+b=D ∧ 0<b

theorem on_route (opt : Exact E s t D) (low : Along E s t H L D)
    (p : ProperPrefix E s t D u) : Simple E H L (L*D) s u := by
  obtain ⟨q,b,w,eq,long⟩ := p
  induction q generalizing b with
  | start =>
    have h := low.priced (a:=Walk.root) w eq long
    exact .start (by simpa using h)
  | @step v y prior e ih =>
    have frontier := prior.good
    have first := frontier.1
    change Walk E y b t at w
    change v.g+1+b=D at eq
    have pre := ih (b+1) (Walk.cons e w) (by omega) (by omega)
    refine .step pre e ?_ (low.priced (.snoc first e) w eq long)
    intro m
    rcases List.mem_cons.mp m with rfl|m
    · have := opt.2 _ (first.join w)
      omega
    obtain ⟨k,earlier,toward⟩ := frontier.2 _ m
    have := opt.2 _ (toward.join w)
    omega

variable [DecidableEq X]
theorem link_log (enum : Enumerates E next) (p : Linked E s u)
    (H : X → Nat) (L T : Nat) (t : X) (prune : Bool) (fuel : Nat) :
    GoodLog (Linked E s) (visit next H L T t prune fuel u) := by
  induction fuel generalizing u with
  | zero => intro v hv;cases hv
  | succ fuel ih =>
    rw [visit]
    split
    · intro v hv;cases hv
    split
    · intro v hv;cases hv
    have good : GoodLog (Linked E s)
        (forest (visit next H L T t prune fuel) (sons next prune u)) := by
      apply good_forest
      intro v hv
      obtain ⟨y,m,rfl⟩ := List.mem_map.mp hv
      exact ih (.step p ((enum _ y).mp (List.mem_filter.mp m).1))
    cases e : forest (visit next H L T t prune fuel) (sons next prune u) <;>
      rw [e] at good <;>
      intro v hv <;>
      rcases List.mem_cons.mp hv with rfl|w <;> first | exact p | exact good _ w

theorem complete_log (enum : Enumerates E next) (ret : Returns E s t)
    (opt : Exact E s t D) (pos : 0<L) (skip : Gap E s t D r)
    (near : Close E s t H L r) (low : Along E s t H L D)
    (failed : IDAStar.trial next H L s t prune T=.failed (some (L*D)) log)
    (v : Frame X) : v∈log ↔ ProperPrefix E s t D v := by
  have ok := trial_spec enum pos H s t prune T
  rw [failed] at ok
  change Failure next H L T t prune [root s] (some (L*D)) log at ok
  have links : GoodLog (Linked E s) (IDAStar.trial next H L s t prune T) :=
    link_log enum .start H L T t prune _
  rw [failed] at links
  constructor
  · intro m
    obtain ⟨ne,h⟩ := ok.normal v m
    have p := links v m
    have j := ok.greater _ rfl
    obtain ⟨b,q,eq⟩ := fitted ret skip near p.good.1 (Nat.le_trans h (Nat.le_of_lt j))
    refine ⟨p,b,q,eq,?_⟩
    cases q with
    | root => exact False.elim (ne rfl)
    | snoc => omega
  intro p
  exact failure_has ok enum (fun _ e => Nat.le_of_eq (Option.some.inj e)) (on_route opt low p)

#print axioms complete_log
end Geo.Near

