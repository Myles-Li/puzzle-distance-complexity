-- SPDX-License-Identifier: MIT
-- 真实 IDA* 迭代逐轮增加二，恰好失败 r 轮，下一轮成功。记录上轮阈值和展开状态。
import MDFailure
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
namespace OptimalSearch.MD
variable {X : Type} {E : X → X → Prop} {s t x y : X} {next : X → List X}
  {h : X → Nat} {D C T k d n r g : Nat}

open IDAStar
variable [DecidableEq X] {prune : Bool} {u v : Frame X}

def LastRound (E : X → X → Prop) (next : X → List X) (h : X → Nat) (s t : X)
    (prune : Bool) (i : Nat) (prev : Option (FailedRound X)) :=
  (i=0 ∧ prev=none) ∨
  (0<i ∧ ∃ log,
    prev=some ⟨h s+2*(i-1),log⟩ ∧
    trial next h 1 s t prune (h s+2*(i-1))=.failed (some (h s+2*i)) log ∧
    Logs (Budget E h s i) (log.map Frame.x))

theorem to_round (enum : Enumerates E next) (step : UnitStep E h)
    (adm : Admissible E h 1 t) (opt : Exact E s t D)
    (cost : D=h s+2*r) {i : Nat} (le : i≤r) (prune : Bool) :
    ∃ prev, LastRound E next h s t prune i prev ∧
      ∀ fuel, run next h 1 s t prune (i+fuel) =
        iterate next h 1 s t prune fuel (h s+2*i) prev := by
  induction i with
  | zero =>
    refine ⟨none,.inl ⟨rfl,rfl⟩,?_⟩
    intro fuel
    simp [run]
  | succ i ih =>
    obtain ⟨prev,_,eq⟩ := ih (Nat.le_of_succ_le le)
    obtain ⟨log,done,logs⟩ := all_rounds enum step adm opt cost (i:=i)
      le (Nat.le_refl _) (by omega) prune
    refine ⟨_,.inr ⟨Nat.succ_pos _,log,rfl,done,logs⟩,?_⟩
    intro fuel
    rw [show i+1+fuel=i+(fuel+1) by omega,eq,iterate,done]
    rfl

theorem rounds_exact (enum : Enumerates E next) (step : UnitStep E h)
    (adm : Admissible E h 1 t) (opt : Exact E s t D)
    (cost : D=h s+2*r) (prune : Bool) :
    (∀ fuel, fuel≤r → run next h 1 s t prune fuel=none) ∧
    ∃ a, a.goal.x=t ∧ a.goal.g=D ∧ a.threshold=D ∧
      LastRound E next h s t prune r a.last ∧
      (∀ fuel, r<fuel → run next h 1 s t prune fuel=some a) := by
  constructor
  · intro fuel le
    obtain ⟨prev,_,eq⟩ := to_round enum step adm opt cost le prune
    exact eq 0
  obtain ⟨prev,last,eq⟩ := to_round enum step adm opt cost (Nat.le_refl r) prune
  rw [←cost] at eq
  cases res : trial next h 1 s t prune D with
  | failed c l =>
    obtain ⟨j,_,gt,le⟩ := advances enum adm (by decide) opt.1 res
    omega
  | solved u l =>
    have spec := trial_spec enum (by decide : 0<1) h s t prune D
    rw [res] at spec
    obtain ⟨goal,w,le⟩ := spec
    have := opt.2 _ w
    refine ⟨⟨u,D,prev,l⟩,goal,show u.g=D by omega,rfl,last,?_⟩
    intro fuel enough
    rw [show fuel=r+((fuel-r-1)+1) by omega,eq,iterate,res]

theorem last_exact (enum : Enumerates E next) (step : UnitStep E h)
    (adm : Admissible E h 1 t) (opt : Exact E s t D)
    (cost : D=h s+2*r) (pos : 0<r) (prune : Bool) :
    ∃ a log, run next h 1 s t prune (D+1)=some a ∧
      a.last=some ⟨D-2,log⟩ ∧ a.goal.x=t ∧ a.goal.g=D ∧ a.threshold=D ∧
      trial next h 1 s t prune (D-2)=.failed (some D) log ∧
      Logs (Budget E h s r) (log.map Frame.x) := by
  obtain ⟨_,a,goal,depth,price,prior,done⟩ := rounds_exact enum step adm opt cost prune
  rcases prior with ⟨rfl,_⟩|⟨_,log,prev,res,logs⟩
  · omega
  rw [show h s+2*(r-1)=D-2 by omega] at prev res
  rw [←cost] at res
  exact ⟨a,log,done _ (by omega),prev,goal,depth,price,res,logs⟩

end OptimalSearch.MD
#print axioms OptimalSearch.MD.to_round
#print axioms OptimalSearch.MD.rounds_exact
#print axioms OptimalSearch.MD.last_exact
