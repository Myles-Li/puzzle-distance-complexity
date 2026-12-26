-- SPDX-License-Identifier: MIT
-- 验优的整段执行正好停在严格低键前缀之后。最小键等于 D 时立即停止。
import MDAStar
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
namespace OptimalSearch.MD
variable {X : Type} {E : X → X → Prop} {s t x y : X} {next : X → List X}
  {h : X → Nat} {D C T k d n r g : Nat}

open AStar
variable [DecidableEq X] {st : State X} {u v : Node X}

theorem check_cut {fuel : Nat} {final : State X}
    (tr : PrefixRun next h 1 s t n st) (low : Low h D st)
    (done : check next h 1 D t fuel st=some (true,final)) :
    ∃ m, Cut next h s t D m final := by
  induction fuel generalizing st n with
  | zero => contradiction
  | succ k ih =>
    cases sel : pick h 1 st.queue with
    | none => simp [check,sel] at done
    | some u =>
      have least := pick_minimum _ _ sel
      by_cases big : D≤score h 1 u
      · have upper : Above h 1 D st.queue :=
          fun v hv => by rw [Nat.one_mul]; exact Nat.le_trans big (least.2 v hv)
        simp [check,sel,big] at done
        subst final
        exact ⟨_,tr,upper,low⟩
      by_cases goal : u.x=t
      · simp [check,sel,big,goal] at done
      simp [check,sel,big,goal] at done
      apply ih (.step tr least goal) _ done
      intro v hv
      rcases List.mem_cons.mp hv with rfl|old
      · omega
      exact low v old

theorem check_logs (enum : Enumerates E next) (step : UnitStep E h)
    (adm : Admissible E h 1 t) (opt : Exact E s t D) (cost : D=h s+2*r) :
    (∃ fuel final, check next h 1 D t fuel (init s)=some (true,final)) ∧
    ∀ fuel b final, check next h 1 D t fuel (init s)=some (b,final) →
      b=true ∧ Logs (Budget E h s r) (final.history.map Node.x) ∧
      Distinct (final.history.map Node.x) := by
  obtain ⟨exist,every⟩ := AStar.verify_exact enum adm (by decide) opt
  refine ⟨exist,?_⟩
  intro fuel b f out
  obtain ⟨rfl,_⟩ := every _ _ _ out
  obtain ⟨n,p⟩ := check_cut .initRun (by intro _ h; contradiction) out
  obtain ⟨logs,clean,_⟩ := cut_logs enum step cost p
  exact ⟨rfl,logs,clean⟩

def BeforeBound (E : X → X → Prop) (next : X → List X) (h : X → Nat)
    (s t : X) (D r : Nat) (st : State X) :=
  ∃ m first late, Cut next h s t D m first ∧
    st.history=late++first.history ∧ (∀ v∈late, D≤score h 1 v) ∧
    Logs (Budget E h s r) (first.history.map Node.x) ∧
    Distinct (first.history.map Node.x) ∧ first.history.length=m

theorem solve_logs (enum : Enumerates E next) (step : UnitStep E h)
    (opt : Exact E s t D) (cost : D=h s+2*r)
    (tr : PrefixRun next h 1 s t n st) (least : Minimum h 1 st.queue u) (goal : u.x=t) :
    BeforeBound E next h s t D r st := by
  have high := popped_above (run_inv enum tr) opt.2 least goal
  obtain ⟨m,f,ls,c,a,b⟩ := cut_of_above enum step tr high
  exact ⟨m,f,ls,c,a,b,cut_logs enum step cost c⟩

end OptimalSearch.MD
#print axioms OptimalSearch.MD.check_logs
#print axioms OptimalSearch.MD.solve_logs
