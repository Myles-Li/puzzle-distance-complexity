-- SPDX-License-Identifier: MIT
-- 从任意前缀切入深优先后只需 D 减当前最高深度次展开。
import TieSwitch
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace OptimalSearch.AStar.Tie
variable {X I : Type} {E : X → X → Prop} {s t x y : X} {next : X → List X}
  {h : X → Nat} {scale C D k d n : Nat} {st : State X} {u v : Node X}
  {deep : Bool} {q : List (Node X)}

variable [DecidableEq X]

theorem finish_depth (enum : Enumerates E next) (ret : Returns E s t)
    (opt : Exact E s t D) (pos : 0<scale)
    {fuel : Nat} (p : PrefixRun next (exactH E t scale) scale s t n st)
    (level : Level E s t D k st) (room : remaining next s D st<fuel) :
    ∃ m f v, switched next (exactH E t scale) scale t fuel 0 st=some (f,v) ∧
      PrefixRun next (exactH E t scale) scale s t m f ∧
      Minimum (exactH E t scale) scale f.queue v ∧ v.x=t ∧ m+k=n+D := by
  induction fuel generalizing n st k with
  | zero => omega
  | succ fuel ih =>
    have iv := run_inv enum p
    have adm := admissible_exact E t scale
    rcases choice (exactH E t scale) scale true st.queue with empty|⟨u,picked,best⟩
    · obtain ⟨v,hv,_⟩ := nonempty iv adm opt.1
      rw [empty] at hv
      contradiction
    have e := level.highest iv opt ret pos best
    by_cases goal : u.x=t
    · have val := pop_optimal iv adm pos best.least goal
      have price := Nat.le_antisymm (val.2 _ opt.1) (opt.2 _ val.1)
      exact ⟨n,st,u,by simp [switched,picked,goal],p,best.least,goal,by omega⟩
    have good := minimum_interval iv ret opt pos best.least
    obtain ⟨j,_,_,rise,new⟩ := level.advance iv enum opt best.1 good goal
    have higher := rise e
    have w := consumes enum iv adm pos opt.1 best.least
    obtain ⟨m,f,v,result,done,least,root,size⟩ :=
      ih (.step p best.least goal) new (by omega)
    exact ⟨m,f,v,by simp [switched,picked,goal,result],done,least,root,by omega⟩

def Counts (next : X → List X) (h : X → Nat) (scale : Nat) (s t : X) (D k : Nat) :=
  ∃ early f v, early≤k ∧
    switched next h scale t (allowance next s D) early (init s)=some (f,v) ∧
    cardinal (f.history.map Node.x)=k

theorem count_at (enum : Enumerates E next) (ret : Returns E s t)
    (opt : Exact E s t D) (pos : 0<scale)
    (e : Early next (exactH E t scale) scale s t n st)
    (level : Level E s t D k st) {m : Nat} (len : m+k=n+D) :
    Counts next (exactH E t scale) scale s t D m := by
  have p := e.trace.prefixRun
  have budget := run_bound enum (admissible_exact E t scale) pos opt.1 p
  let fuel := allowance next s D-n
  have eq : allowance next s D=n+fuel := by
    dsimp only [fuel,allowance]
    omega
  have room : remaining next s D st<fuel := by
    dsimp only [fuel,allowance]
    omega
  obtain ⟨j,f,v,result,done,_,_,size⟩ := finish_depth enum ret opt pos p level room
  have bound := level.le
  refine ⟨n,f,v,by omega,?_,?_⟩
  · rw [eq]
    exact (e.replay fuel 0).trans result
  rw [exact_count enum ret opt pos done]
  omega

end OptimalSearch.AStar.Tie
#print axioms OptimalSearch.AStar.Tie.finish_depth
#print axioms OptimalSearch.AStar.Tie.count_at
