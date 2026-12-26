-- SPDX-License-Identifier: MIT
-- 固定同深平局的队列次序。浅优先步数每加一，总展开数只会不变或多一。
import TieRange
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace OptimalSearch.AStar.Tie
variable {X I : Type} {E : X → X → Prop} {s t x y : X} {next : X → List X}
  {h : X → Nat} {scale C D k d n : Nat} {st : State X} {u v : Node X}
  {deep : Bool} {q : List (Node X)}

variable [DecidableEq X]

-- 运行完整终止时返回的展开状态数。下文证明所考察每一步预算均会成功。
def profile (next : X → List X) (h : X → Nat) (scale : Nat) (s t : X) (D warm : Nat) : Nat :=
  match switched next h scale t (allowance next s D) warm (init s) with
  | none => 0
  | some (f,_) => cardinal (f.history.map Node.x)

theorem exact_at (enum : Enumerates E next) (ret : Returns E s t)
    (opt : Exact E s t D) (pos : 0<scale)
    (e : Early next (exactH E t scale) scale s t n st) (l : Level E s t D k st) :
    profile next (exactH E t scale) scale s t D n + k = n+D := by
  have p := e.trace.prefixRun
  have budget := run_bound enum (admissible_exact E t scale) pos opt.1 p
  let fuel := allowance next s D-n
  have eq : allowance next s D=n+fuel := by
    dsimp only [fuel,allowance]; omega
  have room : remaining next s D st<fuel := by
    dsimp only [fuel,allowance]; omega
  obtain ⟨j,f,v,result,done,_,_,size⟩ := finish_depth enum ret opt pos p l room
  unfold profile
  rw [eq,show n=n+0 from rfl]
  change (match switched next (exactH E t scale) scale t (n+fuel) (n+0) (init s) with
     | none => 0
     | some (f,_) => cardinal (f.history.map Node.x)) + k = n+D
  rw [e.replay,result]
  exact (congrArg (fun x => x+k) (exact_count enum ret opt pos done)).trans size

def UnitRises (f : Nat → Nat) (n : Nat) :=
  ∀ i, i<n → f i≤f (i+1) ∧ f (i+1)≤f i+1

theorem increasing_until (enum : Enumerates E next) (ret : Returns E s t)
    (opt : Exact E s t D) (pos : 0<scale)
    (e : Early next (exactH E t scale) scale s t n st) :
    UnitRises (profile next (exactH E t scale) scale s t D) n := by
  induction e with
  | start => exact fun i hi => False.elim (Nat.not_lt_zero _ hi)
  | @step n st u prior picked best more ih =>
    intro i hi
    by_cases before : i<n
    · exact ih i before
    have atLast : i=n := by omega
    subst i
    have iv := prior.trace.inv enum
    have mid := minimum_interval iv ret opt pos best.least
    obtain ⟨k,level,_⟩ := prefix_range enum ret opt pos prior
    obtain ⟨j,a,b,_,new⟩ := level.advance iv enum opt best.1 mid more
    have prev := exact_at enum ret opt pos prior level
    have curr := exact_at enum ret opt pos (.step prior picked best more) new
    omega

theorem profile_zero (enum : Enumerates E next) (ret : Returns E s t)
    (opt : Exact E s t D) (pos : 0<scale) :
    profile next (exactH E t scale) scale s t D 0=D := by
  simpa using exact_at enum ret opt pos .start (level_start opt)

theorem profile_curve (enum : Enumerates E next) (ret : Returns E s t)
    (opt : Exact E s t D) (pos : 0<scale) :
    ∃ xs, IntervalList E s t D xs ∧
      let f := profile next (exactH E t scale) scale s t D
      f 0=D ∧ f xs.length=xs.length ∧ UnitRises f xs.length := by
  have adm := admissible_exact E t scale
  obtain ⟨n,st,u,p,best,goal⟩ := early_end enum adm pos opt.1 .start (Nat.lt_succ_self _)
  have done : Done next (exactH E t scale) scale s t false n st u := ⟨p.trace,best,goal⟩
  have cover := shallow_exact enum ret opt pos done
  have clean := past_no_repeat enum ret opt pos p.trace.prefixRun
  refine ⟨st.history.map Node.x,⟨clean,cover⟩,?_⟩
  dsimp only
  rw [List.length_map,p.trace.length]
  refine ⟨profile_zero enum ret opt pos,?_,increasing_until enum ret opt pos p⟩
  obtain ⟨k,level,_⟩ := prefix_range enum ret opt pos p
  have total := exact_at enum ret opt pos p level
  have below := level.le
  have high := level.cap _ best.1
  have solved := done.optimal enum adm pos
  have low := opt.2 _ solved.1
  omega

end OptimalSearch.AStar.Tie
#print axioms OptimalSearch.AStar.Tie.profile_curve
