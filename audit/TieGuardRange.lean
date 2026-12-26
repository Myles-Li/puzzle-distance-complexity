-- SPDX-License-Identifier: MIT
-- 带同键目标优先的完整展开次数谱。长度为零的情形另列。
import TieGuardProfile
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
namespace OptimalSearch.AStar.Tie
variable {X : Type} {E : X → X → Prop} {s t x : X} {next : X → List X}
  {h : X → Nat} {scale D k d n r : Nat} {st : State X} {u v : Node X}

theorem UnitRises.fill {f : Nat → Nat} (rise : UnitRises f n)
    {k : Nat} (lo : f 0≤k) (hi : k≤f n) :
    ∃ i, i≤n ∧ f i=k := by
  induction n with
  | zero => exact ⟨0,Nat.le_refl _,by omega⟩
  | succ n ih =>
    by_cases small : k≤f n
    · obtain ⟨i,sm,eq⟩ := ih (fun j a => rise j (Nat.lt_succ_of_lt a)) small
      exact ⟨i,Nat.le.step sm,eq⟩
    have := rise _ (Nat.lt_succ_self _)
    exact ⟨n+1,Nat.le_refl _,by omega⟩

variable [DecidableEq X]

def GuardCount (next : X → List X) (h : X → Nat) (scale : Nat) (s t : X)
    (D k : Nat) : Prop :=
  ∃ early f v, guarded next h scale t (allowance next s D) early (init s)=some (f,v) ∧
    cardinal (f.history.map Node.x)=k

theorem guard_run (enum : Enumerates E next) (ret : Returns E s t)
    (opt : Exact E s t D) (pos : 0<scale) (early : Nat) :
    ∃ f v, guarded next (exactH E t scale) scale t (allowance next s D) early
      (init s)=some (f,v) ∧
      Priority next (exactH E t scale) scale s t
        (cardinal (f.history.map Node.x)) f ∧
      Minimum (exactH E t scale) scale f.queue v ∧ v.x=t := by
  obtain ⟨k,f,v,result,p,least,goal,_⟩ := guarded_runs enum ret opt pos early .start
    (show remaining next s D (init s)<allowance next s D from Nat.lt_succ_self _)
  exact ⟨f,v,result,by rw [exact_count enum ret opt pos p.ordinary]; exact p,least,goal⟩

theorem guard_range (enum : Enumerates E next) (ret : Returns E s t)
    (opt : Exact E s t D) (pos : 0<scale) (diff : 0<D) :
    ∃ xs, FarList E s t D xs ∧
      ∀ k, GuardCount next (exactH E t scale) scale s t D k ↔
        D≤k ∧ k≤xs.length+1 := by
  obtain ⟨xs,far,start,rise,_,final⟩ := guard_curve enum ret opt pos diff
  refine ⟨xs,far,?_⟩
  intro k
  constructor
  · rintro ⟨early,f,v,out,sz⟩
    obtain ⟨a,w,result,p,least,goal⟩ := guard_run enum ret opt pos early
    rw [result] at out
    cases out
    rw [←sz]
    exact Priority.bound enum ret opt pos far p least goal
  rintro ⟨lo,hi⟩
  rw [←start] at lo
  rw [←final xs.length (Nat.le_refl _)] at hi
  obtain ⟨i,_,eq⟩ := rise.fill lo hi
  obtain ⟨f,v,out,_⟩ := guard_run enum ret opt pos i
  unfold guardProfile at eq
  rw [out] at eq
  exact ⟨i,f,v,out,eq⟩

theorem guard_self (next : X → List X) (h : X → Nat) (scale : Nat) (s : X) :
    ∀ k, GuardCount next h scale s s 0 k ↔ k=0 := by
  have res : ∀ early, guarded next h scale s (allowance next s 0) early (init s)=
      some (init s,⟨s,0⟩) := by
    intro i
    simp [guarded,allowance,init,pick]
  intro k
  constructor
  · rintro ⟨i,f,v,out,sz⟩
    rw [res] at out
    cases out
    exact sz.symm
  rintro rfl
  exact ⟨0,_,_,res 0,rfl⟩

end OptimalSearch.AStar.Tie
#print axioms OptimalSearch.AStar.Tie.guard_range
#print axioms OptimalSearch.AStar.Tie.guard_self
