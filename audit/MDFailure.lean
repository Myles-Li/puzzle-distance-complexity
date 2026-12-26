-- SPDX-License-Identifier: MIT
-- 失败一轮的去重集合正好与下一轮阈值的严格低键状态相同。此结论同时涵盖两种祖先剪枝设置。
import MDVisit
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
namespace OptimalSearch.MD
variable {X : Type} {E : X → X → Prop} {s t x y : X} {next : X → List X}
  {h : X → Nat} {D C T k d n r g : Nat}

open IDAStar
variable [DecidableEq X] {prune : Bool} {u v : Frame X}

variable {log : List (Frame X)} {j : Nat}

theorem failed_logs (enum : Enumerates E next) (step : UnitStep E h)
    (done : trial next h 1 s t prune T = .failed (some j) log) (cost : j=h s+2*r) :
    Logs (Budget E h s r) (log.map Frame.x) := by
  have tr := audit_trial enum step s t T prune
  rw [done] at tr
  have spec := trial_spec enum (by decide : 0<1) h s t prune T
  rw [done] at spec
  change Failure next h 1 T t prune [root s] (some j) log at spec
  have gt := spec.greater _ rfl
  intro x
  rw [budget_iff step cost]
  constructor
  · intro hit
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hit
    have low := (spec.normal _ hu).2
    unfold key at low
    exact ⟨u.g,strict_of_cost step (tr.1 _ hu) (by omega)⟩
  rintro ⟨k,p⟩
  obtain ⟨u,hu,e,_⟩ := failed_expands enum (by decide : 0<1) done
    (fun z e => by cases e; omega) p
  exact List.mem_map.mpr ⟨u,hu,e⟩

theorem next_bound (enum : Enumerates E next) (step : UnitStep E h)
    (done : trial next h 1 s t prune T = .failed (some j) log) :
    j≤max (h s) (T+2) ∧ ∃ w, j=h s+2*w := by
  have tr := audit_trial enum step s t T prune
  rw [done] at tr
  obtain ⟨lim,k,x,p,c⟩ := tr.2 j rfl
  obtain ⟨es,a⟩ := trail p
  exact ⟨lim,rises h es,c.trans (a.balance step)⟩

theorem all_rounds (enum : Enumerates E next) (step : UnitStep E h)
    (adm : Admissible E h 1 t) (opt : Exact E s t D)
    (cost : D=h s+2*r) {i : Nat} (low : i<r)
    (le : h s+2*i≤T) (lt : T<h s+2*(i+1)) (prune : Bool) :
    ∃ log, trial next h 1 s t prune T = .failed (some (h s+2*(i+1))) log ∧
      Logs (Budget E h s (i+1)) (log.map Frame.x) := by
  cases done : trial next h 1 s t prune T with
  | solved u log =>
    have spec := trial_spec enum (by decide : 0<1) h s t prune T
    rw [done] at spec
    obtain ⟨_,p,bound⟩ := spec
    have := opt.2 _ p
    omega
  | failed c log =>
    obtain ⟨j,rfl,up,_⟩ := advances enum adm (by decide) opt.1 done
    obtain ⟨hi,w,e⟩ := next_bound enum step done
    have eq : j=h s+2*(i+1) := by omega
    exact ⟨log,by rw [←eq],failed_logs enum step done eq⟩

theorem ida_check (enum : Enumerates E next) (step : UnitStep E h)
    (adm : Admissible E h 1 t) (opt : Exact E s t D)
    (cost : D=h s+2*r) (pos : 0<D) (prune : Bool) :
    ∃ log, trial next h 1 s t prune (D-1)=.failed (some D) log ∧
      Logs (Budget E h s r) (log.map Frame.x) := by
  obtain ⟨log,done,_⟩ := IDAStar.verify_exact enum adm (by decide) pos opt prune
  rw [Nat.one_mul] at done
  exact ⟨log,done,failed_logs enum step done cost⟩

end OptimalSearch.MD
#print axioms OptimalSearch.MD.all_rounds
#print axioms OptimalSearch.MD.ida_check
