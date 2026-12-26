-- SPDX-License-Identifier: MIT
-- 精确估价且目标优先时，展开数曲线等于无目标优先的曲线截去超出上界的末段。
import TieGuardEnd
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
namespace OptimalSearch.AStar.Tie
variable {X : Type} {E : X → X → Prop} {s t x : X} {next : X → List X}
  {h : X → Nat} {scale D k d n r : Nat} {st : State X} {u v : Node X}

variable [DecidableEq X]

def guardProfile (next : X → List X) (h : X → Nat) (scale : Nat) (s t : X)
    (D warm : Nat) : Nat :=
  match guarded next h scale t (allowance next s D) warm (init s) with
  | none => 0
  | some (f,_) => cardinal (f.history.map Node.x)

theorem guard_profile_total (enum : Enumerates E next) (ret : Returns E s t)
    (opt : Exact E s t D) (pos : 0<scale)
    (e : Cold next (exactH E t scale) scale s t n st)
    {xs : List X} (far : FarList E s t D xs) (left : Nat) :
    let f := guardProfile next (exactH E t scale) scale s t D
    n≤f (n+left) ∧ f (n+left)≤xs.length+1 := by
  have p := e.priority
  have budget := run_bound enum (admissible_exact E t scale) pos opt.1 p.ordinary
  let fuel := allowance next s D-n
  have eq : allowance next s D=n+fuel := by
    dsimp only [fuel,allowance]; omega
  have room : remaining next s D st<fuel := by
    dsimp only [fuel,allowance]; omega
  obtain ⟨j,f,v,result,done,best,goal,lo⟩ := guarded_runs enum ret opt pos left p room
  have hi := (Priority.bound enum ret opt pos far done best goal).2
  dsimp only [guardProfile]
  rw [eq,e.replay,result]
  dsimp only
  rw [exact_count enum ret opt pos done.ordinary]
  exact ⟨lo,hi⟩

theorem Cold.same (e : Cold next h scale s t n st) {i : Nat}
    (small : i≤n) (room : n≤allowance next s D) :
    guardProfile next h scale s t D i = profile next h scale s t D i := by
  obtain ⟨f,x⟩ := e.take small
  let fuel := allowance next s D-i
  have eq : allowance next s D=i+fuel := by dsimp only [fuel]; omega
  unfold guardProfile profile
  have same : guarded next h scale t (allowance next s D) i (init s) =
      switched next h scale t (allowance next s D) i (init s) := by
    rw [eq]
    exact (x.replay fuel 0).trans ((guarded_zero _ _ _ _ fuel f).trans
      (x.early.replay fuel 0).symm)
  rw [same]
  cases switched next h scale t (allowance next s D) i (init s) <;> rfl

theorem guard_curve (enum : Enumerates E next) (ret : Returns E s t)
    (opt : Exact E s t D) (pos : 0<scale) (diff : 0<D) :
    ∃ xs, FarList E s t D xs ∧
      let f := guardProfile next (exactH E t scale) scale s t D
      f 0=D ∧ UnitRises f xs.length ∧
      (∀ i, f i=profile next (exactH E t scale) scale s t D (min i xs.length)) ∧
      (∀ i, xs.length≤i → f i=xs.length+1) := by
  obtain ⟨m,a,u,e,clear,picked,best,last⟩ := cold_last enum ret opt pos
    .start (start_clear opt diff) (Nat.lt_succ_self _)
  have tr := e.early.trace.prefixRun
  have far := far_list enum ret opt pos tr clear best last
  have iv := run_inv enum tr
  obtain ⟨r,l⟩ := level_of_prefix enum ret opt pos tr
  have lower := l.cap _ best.1
  have upper := (l.clear iv opt).mp clear
  have budget := run_bound enum (admissible_exact E t scale) pos opt.1 tr
  have room : m≤allowance next s D := by unfold allowance; omega
  let f := guardProfile next (exactH E t scale) scale s t D
  have endeq : f m=m+1 := by
    have exact := exact_at enum ret opt pos e.early l
    dsimp only [f]
    rw [e.same (Nat.le_refl _) room]
    omega
  have sat : ∀ i, m≤i → f i=m+1 := by
    intro i small
    by_cases eq : i=m
    · exact eq ▸ endeq
    have bounds := guard_profile_total enum ret opt pos (.step e picked best clear)
      far (i-(m+1))
    rw [show m+1+(i-(m+1))=i by omega,List.length_map,e.early.trace.length] at bounds
    exact Nat.le_antisymm bounds.2 bounds.1
  refine ⟨_,far,?_⟩
  dsimp only
  rw [List.length_map,e.early.trace.length]
  refine ⟨(e.same (Nat.zero_le _) room).trans (profile_zero enum ret opt pos),?_,?_,sat⟩
  · intro i small
    rw [e.same (Nat.le_of_lt small) room,e.same small room]
    exact increasing_until enum ret opt pos e.early i small
  intro i
  by_cases small : i≤m
  · rw [Nat.min_eq_left small,e.same small room]
  rw [Nat.min_eq_right (by omega : m≤i),←e.same (Nat.le_refl _) room]
  exact (sat _ (by omega)).trans endeq.symm

end OptimalSearch.AStar.Tie
#print axioms OptimalSearch.AStar.Tie.guard_curve
