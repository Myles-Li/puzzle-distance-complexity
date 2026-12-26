-- SPDX-License-Identifier: MIT
-- 建议序列任意时仍保证最优，合法历史则可精确重放。
import TieGuide
import TieStop
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace OptimalSearch.AStar.Tie
variable {X I : Type} {E : X → X → Prop} {s t x y : X} {next : X → List X}
  {h : X → Nat} {scale C D k d n : Nat} {st : State X} {u v : Node X}
  {deep : Bool} {q : List (Node X)}

variable [DecidableEq X]

theorem reaches_guided (enum : Enumerates E next) (adm : Admissible E h scale t)
    (positive : 0<scale) (sol : Walk E s D t)
    {fuel : Nat} (prior : Trace next h scale s t deep n st)
    (enough : remaining next s D st < fuel) (guide : List (Node X)) :
    ∃ final u k, guided next h scale t deep fuel guide st=some (final,u) ∧
      Done next h scale s t deep k final u := by
  induction fuel generalizing st n guide with
  | zero => omega
  | succ fuel ih =>
    have inv := prior.inv enum
    rcases suggested h scale deep st.queue guide with empty|⟨u,picked,best⟩
    · obtain ⟨v,hv,_⟩ := nonempty inv adm sol
      rw [empty] at hv
      contradiction
    by_cases goal : u.x=t
    · exact ⟨st,u,n,by simp [guided,picked,goal],prior,best,goal⟩
    have w := consumes enum inv adm positive sol best.least
    obtain ⟨final,v,k,out,done⟩ :=
      ih (.step prior best goal) (by omega) (guide.drop 1)
    exact ⟨final,v,k,by simp [guided,picked,goal,out],done⟩

theorem solves_guided (enum : Enumerates E next) (adm : Admissible E h scale t)
    (positive : 0<scale) (sol : Walk E s D t) (deep : Bool)
    (guide : List (Node X)) :
    ∃ st u n, guided next h scale t deep (allowance next s D) guide (init s)=some (st,u) ∧
      Done next h scale s t deep n st u ∧ Exact E s t u.g := by
  obtain ⟨st,u,n,r,p⟩ :=
    reaches_guided (deep:=deep) enum adm positive sol .start (Nat.lt_succ_self _) guide
  exact ⟨st,u,n,r,p,p.optimal enum adm positive⟩

theorem replay_shortest (enum : Enumerates E next) (adm : Admissible E h scale t)
    (m : Monotone E h scale) (sat : h s=scale*D) (opt : Exact E s t D)
    {past : List (Node X)} (p : Chain E s past ⟨t,D⟩) :
    ∃ st, guided next h scale t true (D+1) (past.reverse++[⟨t,D⟩]) (init s)=some (st,⟨t,D⟩) ∧
      Done next h scale s t true D st ⟨t,D⟩ ∧ st.history=past := by
  obtain ⟨st,tr,eq,best⟩ := realize enum adm m sat opt p (d:=0) .root rfl
  have done : Done next h scale s t true D st ⟨t,D⟩ := ⟨tr,best,rfl⟩
  exact ⟨st,by rw [←eq]; exact full_replay done 0,done,eq⟩

theorem deep_iff (enum : Enumerates E next)
    (rev : ∀ ⦃a b⦄, E a b → E b a) (opt : Exact E s t D) (pos : 0<scale)
    (past : List (Node X)) :
    Chain E s past ⟨t,D⟩ ↔
      ∃ st, guided next (exactH E t scale) scale t true (D+1)
        (past.reverse++[⟨t,D⟩]) (init s)=some (st,⟨t,D⟩) ∧
      Done next (exactH E t scale) scale s t true D st ⟨t,D⟩ ∧ st.history=past := by
  constructor
  · intro path
    have mon : Monotone E (exactH E t scale) scale :=
      fun {_ _} e => Relative.top_consistent rev t scale 0 e
    exact replay_shortest enum (admissible_exact E t scale) mon (exact_root opt scale) opt path
  rintro ⟨st,_,done,e⟩
  rw [←e]
  exact (deep_exact enum (returns_of_reverse rev opt.1) opt pos done).2.2

end OptimalSearch.AStar.Tie
#print axioms OptimalSearch.AStar.Tie.solves_guided
#print axioms OptimalSearch.AStar.Tie.replay_shortest
#print axioms OptimalSearch.AStar.Tie.deep_iff
