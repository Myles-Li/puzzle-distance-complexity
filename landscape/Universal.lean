/-
SPDX-License-Identifier: MIT
任意停止运行的结论。相同程序使用不同计步上界，只要返回成功，结果相同。
A* 另给任意最小键平局选择的结论。枚举次序可任取。
-/
import Verify
namespace OptimalSearch
variable {X I : Type} [DecidableEq X] {s t : X} {E : X → X → Prop}
    {D C scale fuel fuel' : Nat} {next : X → List X} {h : X → Nat}

theorem AStar.run_unique {st : AStar.State X} {u v : State X × Node X}
    (one : run next h scale t fuel st=some u)
    (two : run next h scale t fuel' st=some v) : u=v := by
  induction fuel generalizing st fuel' with
  | zero => contradiction
  | succ k ih =>
    cases fuel' with
    | zero => contradiction
    | succ l =>
      cases e : pick h scale st.queue with
      | none => simp [run,e] at one
      | some a =>
        by_cases win : a.x=t
        · simp [run,e,win] at one two
          exact one.symm.trans two
        · simp [run,e,win] at one two
          exact ih one two

theorem IDAStar.iterate_unique {T : Nat} {prev : Option (FailedRound X)} {r u : Answer X}
    {prune : Bool}
    (one : iterate next h scale s t prune fuel T prev=some r)
    (two : iterate next h scale s t prune fuel' T prev=some u) : r=u := by
  induction fuel generalizing T prev fuel' with
  | zero => contradiction
  | succ k ih =>
    cases fuel' with
    | zero => contradiction
    | succ l =>
      cases e : trial next h scale s t prune T with
      | solved goal log =>
        simp [iterate,e] at one two
        exact one.symm.trans two
      | failed cut log =>
        cases cut with
        | none => simp [iterate,e] at one
        | some b =>
          simp [iterate,e] at one two
          exact ih one two

def EveryRun (E : X → X → Prop) (next : X → List X) (h : X → Nat)
    (scale : Nat) (s t : X) (prune : Bool) (M : Nat) : Prop :=
  (∃ k st u, AStar.run next h scale t k (AStar.init s)=some (st,u)) ∧
  (∀ k st u, AStar.run next h scale t k (AStar.init s)=some (st,u) →
    Exact E s t u.g ∧ M≤cardinal (st.history.map AStar.Node.x)) ∧
  (∀ k st u, AStar.PrefixRun next h scale s t k st →
    AStar.Minimum h scale st.queue u → u.x=t →
    Exact E s t u.g ∧ M≤cardinal (st.history.map AStar.Node.x)) ∧
  (∃ k r, IDAStar.run next h scale s t prune k=some r) ∧
  (∀ k r, IDAStar.run next h scale s t prune k=some r →
    Exact E s t r.goal.g ∧ ∃ a, r.last=some a ∧
    IDAStar.trial next h scale s t prune a.threshold = .failed (some r.threshold) a.log ∧
    a.threshold < r.threshold ∧ r.threshold=scale*r.goal.g ∧
    M≤cardinal (a.log.map IDAStar.Frame.x))

theorem every_run (enum : Enumerates E next) (adm : Admissible E h scale t)
    (positive : 0<scale) (sol : Walk E s D t) (lower : ∀ k, Walk E s k t → C≤k)
    (first : h s < scale*C) (prune : Bool)
    (out : I → X) (inj : ∀ i j, out i=out j → i=j)
    (small : ∀ i, ∃ k, Strict E h scale C s k (out i))
    (codes : List I) (distinct : Distinct codes) :
    EveryRun E next h scale s t prune codes.length := by
  obtain ⟨st,u,r,a,runA,runI,last,bad,up,eq,optA,optI,_,large⟩ :=
    both enum adm positive sol lower first prune out inj small
  obtain ⟨sizeA,sizeI⟩ := large codes distinct
  refine ⟨⟨_,_,_,runA⟩,?_,?_,⟨_,_,runI⟩,?_⟩
  · intro k w v done
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (AStar.run_unique runA done)
    exact ⟨optA,sizeA⟩
  · intro k w v done least goal
    obtain ⟨opt,log⟩ := AStar.correct_any_tie enum adm positive lower done least goal
    refine ⟨opt,count_codes inj distinct _ ?_⟩
    intro i
    obtain ⟨g,p⟩ := small i
    obtain ⟨q,mem,hit,_⟩ := log _ _ p
    exact List.mem_map.mpr ⟨q,mem,hit⟩
  · intro k v done
    have same := IDAStar.iterate_unique runI done
    subst v
    exact ⟨optI,a,last,bad,up,eq,sizeI⟩

def VerifyRuns (next : X → List X) (h : X → Nat) (scale : Nat)
    (s t : X) (D : Nat) (prune : Bool) (M : Nat) : Prop :=
  (∃ k st, AStar.check next h scale D t k (AStar.init s)=some (true,st)) ∧
  (∀ k b st, AStar.check next h scale D t k (AStar.init s)=some (b,st) →
    b=true ∧ M≤cardinal (st.history.map AStar.Node.x)) ∧
  (∀ k st, AStar.PrefixRun next h scale s t k st → AStar.Above h scale D st.queue →
    M≤cardinal (st.history.map AStar.Node.x)) ∧
  (∃ log, IDAStar.trial next h scale s t prune (scale*D-1) = .failed (some (scale*D)) log ∧
    M≤cardinal (log.map IDAStar.Frame.x))

theorem every_verify (enum : Enumerates E next) (adm : Admissible E h scale t)
    (positive : 0<scale) (posD : 0<D) (optimal : Exact E s t D) (low : C≤D)
    (prune : Bool) (out : I → X) (inj : ∀ i j, out i=out j → i=j)
    (small : ∀ i, ∃ k, Strict E h scale C s k (out i))
    (codes : List I) (distinct : Distinct codes) :
    VerifyRuns next h scale s t D prune codes.length := by
  obtain ⟨has,accept⟩ := AStar.verify_exact enum adm positive optimal
  obtain ⟨log,trial,cover⟩ := IDAStar.verify_exact enum adm positive posD optimal prune
  have bound (st : AStar.State X)
      (w : ∀ k x, Strict E h scale D s k x → AStar.Witness st.history x k) :
      codes.length≤cardinal (st.history.map AStar.Node.x) := by
    apply count_codes inj distinct
    intro i
    obtain ⟨_,p⟩ := small i
    obtain ⟨q,mem,hit,_⟩ := w _ _ (p.loosen low)
    exact List.mem_map.mpr ⟨q,mem,hit⟩
  refine ⟨has,?_,?_,log,trial,count_codes inj distinct _ ?_⟩
  · intro k b st done
    obtain ⟨ok,w⟩ := accept _ _ _ done
    exact ⟨ok,bound st w⟩
  · intro k st done stop
    exact bound st (AStar.incumbent enum adm positive optimal.1 done stop).2
  · intro i
    obtain ⟨_,p⟩ := small i
    obtain ⟨q,mem,hit,_⟩ := cover _ _ (p.loosen low)
    exact List.mem_map.mpr ⟨q,mem,hit⟩

#print axioms every_run
#print axioms every_verify
end OptimalSearch
