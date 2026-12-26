/-
SPDX-License-Identifier: MIT
已给出一条合法路线时，用 A* 队首或 IDA* 一轮检查能否严格缩短。
两项验优程序直接使用先前已定义的松弛和深搜。计步参数不参与正确性条件。
-/
import BothSearch
open OptimalSearch
namespace OptimalSearch

variable {X : Type} [DecidableEq X] {s t : X} {E : X → X → Prop}
    {D C scale fuel : Nat} {next : X → List X} {h : X → Nat}

theorem Strict.loosen {k : Nat} {x : X} (p : Strict E h scale C s k x)
    (le : C≤D) : Strict E h scale D s k x := by
  have w := Nat.mul_le_mul_left scale le
  induction p with
  | root a => exact .root (by omega)
  | snoc _ e b ih => exact .snoc ih e (by omega)

namespace AStar

-- 先检查是否已排除更短解。只有在界内弹出目标时才拒绝候选解。
def check (next : X → List X) (h : X → Nat) (scale D : Nat) (t : X) :
    Nat → State X → Option (Bool × State X)
  | 0, _ => none
  | k+1, st =>
    match pick h scale st.queue with
    | none => none
    | some u =>
      if scale*D ≤ score h scale u then some (true,st)
      else if u.x=t then some (false,st)
      else check next h scale D t k (expand next st u)

variable {n : Nat} {st : State X}

theorem check_stop (enum : Enumerates E next) (adm : Admissible E h scale t)
    (positive : 0<scale) (sol : Walk E s D t)
    (prior : PrefixRun next h scale s t n st)
    (enough : remaining next s D st < fuel) :
    ∃ b u, check next h scale D t fuel st=some (b,u) := by
  induction fuel generalizing n st with
  | zero => omega
  | succ k ih =>
    have iv := run_inv enum prior
    cases e : pick h scale st.queue with
    | none =>
      obtain ⟨u,mem,_⟩ := nonempty iv adm sol
      rw [pick_empty _ _ _ e] at mem
      contradiction
    | some u =>
      rw [check,e]
      by_cases big : scale*D≤score h scale u
      · exact ⟨true,st,by simp [big]⟩
      by_cases win : u.x=t
      · exact ⟨false,st,by simp [big,win]⟩
      have least := pick_minimum h scale e
      have shrink := consumes enum iv adm positive sol least
      simp only [if_neg big,if_neg win]
      exact ih (.step prior least win) (by omega)

-- 任一成功返回的运行都满足双向正确性，不需要运行前计算候选路径数。
theorem check_result (enum : Enumerates E next) (adm : Admissible E h scale t)
    (positive : 0<scale) (sol : Walk E s D t)
    (prior : PrefixRun next h scale s t n st)
    {b : Bool} {final : State X}
    (done : check next h scale D t fuel st=some (b,final)) :
    (b=true ↔ Exact E s t D) ∧
    (b=true → ∀ k x, Strict E h scale D s k x → Witness final.history x k) := by
  induction fuel generalizing n st with
  | zero => contradiction
  | succ k ih =>
    cases e : pick h scale st.queue with
    | none => simp [check,e] at done
    | some u =>
      have least := pick_minimum h scale e
      by_cases big : scale*D≤score h scale u
      · have above : Above h scale D st.queue := fun a ha => Nat.le_trans big (least.2 _ ha)
        obtain ⟨optimal,log⟩ := incumbent enum adm positive sol prior above
        simp [check,e,big] at done
        obtain ⟨rfl,rfl⟩ := done
        exact ⟨⟨fun _ => optimal,fun _ => rfl⟩,fun _ => log⟩
      by_cases win : u.x=t
      · have short := (pop_optimal (run_inv enum prior) adm positive least win).1
        have reject : ¬Exact E s t D := by
          intro ok
          have := Nat.mul_le_mul_left scale (ok.2 _ short)
          unfold score at big
          omega
        simp [check,e,big,win] at done
        obtain ⟨rfl,rfl⟩ := done
        simp [reject]
      simp [check,e,big,win] at done
      exact ih (.step prior least win) done

theorem verify_exact (enum : Enumerates E next) (adm : Admissible E h scale t)
    (positive : 0<scale) (optimal : Exact E s t D) :
    (∃ k final, check next h scale D t k (init s) = some (true,final)) ∧
    (∀ k b final, check next h scale D t k (init s) = some (b,final) → b=true ∧
      ∀ g x, Strict E h scale D s g x → Witness final.history x g) := by
  have every : ∀ k b final, check next h scale D t k (init s)=some (b,final) →
      b=true ∧ ∀ g x, Strict E h scale D s g x → Witness final.history x g := by
    intro k b final done
    have r := check_result enum adm positive optimal.1 .initRun done
    exact ⟨r.1.mpr optimal,r.2 (r.1.mpr optimal)⟩
  obtain ⟨b,f,done⟩ := check_stop enum adm positive optimal.1 .initRun (Nat.lt_succ_self _)
  rw [(every _ _ _ done).1] at done
  exact ⟨⟨_,_,done⟩,every⟩

end AStar

namespace IDAStar

-- 正长度候选的严格改善判据。成功意味着存在更短路线。
theorem accepts_iff (enum : Enumerates E next) (adm : Admissible E h scale t)
    (positive : 0<scale) (posD : 0<D) (sol : Walk E s D t) (prune : Bool) :
    Exact E s t D ↔ ∃ log, trial next h scale s t prune (scale*D-1) =
      .failed (some (scale*D)) log := by
  have pos := Nat.mul_pos positive posD
  constructor
  · intro optimal
    cases e : trial next h scale s t prune (scale*D-1) with
    | solved u l =>
      have spec := trial_spec enum positive h s t prune (scale*D-1)
      rw [e] at spec
      obtain ⟨_,p,bound⟩ := spec
      have := Nat.mul_le_mul_left scale (optimal.2 _ p)
      omega
    | failed limit log =>
      obtain ⟨j,ej,up,le⟩ := advances enum adm positive sol e
      have eq : j=scale*D := by omega
      exact ⟨log,by rw [ej,eq]⟩
  · rintro ⟨log,e⟩
    refine ⟨sol,?_⟩
    intro k p
    obtain ⟨j,ej,_,le⟩ := advances enum adm positive p e
    rw [←Option.some.inj ej] at le
    exact Nat.le_of_mul_le_mul_left le positive

theorem verify_exact (enum : Enumerates E next) (adm : Admissible E h scale t)
    (positive : 0<scale) (posD : 0<D) (optimal : Exact E s t D) (prune : Bool) :
    ∃ log, trial next h scale s t prune (scale*D-1) = .failed (some (scale*D)) log ∧
      ∀ g x, Strict E h scale D s g x → Witness log x g := by
  obtain ⟨log,done⟩ := (accepts_iff enum adm positive posD optimal.1 prune).mp optimal
  exact ⟨log,done,fun _ _ p =>
    failed_expands enum positive done (fun _ e => Nat.le_of_eq (Option.some.inj e)) p⟩

end IDAStar
#print axioms AStar.check_result
#print axioms AStar.verify_exact
#print axioms IDAStar.accepts_iff
#print axioms IDAStar.verify_exact
end OptimalSearch
