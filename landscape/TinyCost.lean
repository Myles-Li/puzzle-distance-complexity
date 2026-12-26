/-
SPDX-License-Identifier: MIT
三循环盘上的强制爬山法。首轮用时为离开半径，后续三轮每轮走一步。
任意平局次序、两种成功检查时机均返回最短解。总展开数为单指数。
-/
import TinyLight
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
open Geo.Basin.Mark
namespace Geo.Basin.Tiny
set_option maxHeartbeats 1350000
variable {n k l r p R : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}


variable {early : Bool} {steps cost rounds : Nat} {C : Breadth.Log n}

theorem after_first (big : 5≤n) (ok : Solvable n x) (small : score n x≤3) (u : light x)
    (p : EHC.Climb early x y steps cost rounds) :
    steps=rounds ∧ cost≤16*rounds := by
  induction p with
  | stay => exact ⟨rfl,Nat.le_refl _⟩
  | push h _ ih =>
    obtain ⟨one,b,cheap⟩ := tail_cost ok small u h
    obtain ⟨_,good,less,_⟩ := h.result big ok
    obtain ⟨eq,bound⟩ := ih good (by omega) b
    exact ⟨by omega,by omega⟩

theorem head_cost (big : 5≤n) (p : EHC.Phase early (tiny n) y k C) :
    k=2*D n+1 ∧ light y ∧ score n y=3 ∧
      Distinct (Breadth.boards C) ∧ 2^(n-1)≤C.length ∧ C.length≤4^(2*D n+2) := by
  have size : 3≤n := by omega
  have exactLen := first size
  obtain ⟨path,len,gain⟩ := p.log.result exactLen p.success
  subst k
  obtain ⟨Y,reach,inj⟩ := binary (solved size).1 (corner size) (by omega)
  have visit (i) : Y i∈Breadth.boards C :=
    p.log.covers exactLen p.success (reach i) (by unfold D;omega)
  have loc (i) := List.get_of_mem (visit i)
  let f := fun i => Classical.choose (loc i)
  have get (i) : (Breadth.boards C).get (f i)=Y i := Classical.choose_spec (loc i)
  have amount : 2^(n-1)≤(Breadth.boards C).length := by
    apply Ink.distinct_bound (fun i => (f i).val) (fun i => (f i).isLt)
    intro i j e
    have same : f i=f j := Fin.ext e
    exact inj i j ((get i).symm.trans ((congrArg (Breadth.boards C).get same).trans (get j)))
  have low := four size
  exact ⟨rfl,improvement size path (by omega),by omega,p.log.clean,
    by simpa [Breadth.boards] using amount,p.log.bound exactLen⟩

theorem optimal (big : 5≤n) (p : EHC.Climb early x y steps cost rounds)
    (start : x=tiny n) (stop : y=rowGoal n) :
    Exact (RealEdge n) x y steps ∧ steps=2*D n+4 ∧ rounds=4 ∧
      2^(n-1)≤cost ∧ cost≤4^(2*D n+2)+48 := by
  have size : 3≤n := by omega
  have same := four size
  cases p with
  | stay =>
    rw [←start,stop,zero_score] at same
    contradiction
  | @push x y z k l u v C init rest =>
    subst x
    rw [stop] at rest ⊢
    obtain ⟨len,one,three,_,lo,hi⟩ := head_cost big init
    obtain ⟨_,good,_⟩ := init.result big (solved size)
    obtain ⟨eq,small⟩ := after_first big good (by omega) one rest
    have rounds := (rest.result big good).2.2.1
    rw [zero_score] at rounds
    have trueLen : k+l=2*D n+4 := by omega
    exact ⟨by rw [trueLen];exact exact_solution size,trueLen,by omega,by omega,by omega⟩

theorem climb (big : 5≤n) (early : Bool) :
    (∃ steps cost rounds, EHC.Climb early (tiny n) (rowGoal n) steps cost rounds) ∧
    (∀ steps cost rounds, EHC.Climb early (tiny n) (rowGoal n) steps cost rounds →
      Exact (RealEdge n) (tiny n) (rowGoal n) steps ∧ steps=4*n-4 ∧ rounds=4 ∧
      2^(n-1)≤cost ∧ cost≤4^(4*n-6)+48) := by
  refine ⟨EHC.solve early big (solved (by omega)),?_⟩
  intro steps cost rounds plan
  have result := optimal big plan rfl rfl
  rw [show 2*D n+4=4*n-4 by unfold D;omega,
      show 2*D n+2=4*n-6 by unfold D;omega] at result
  exact result

#print axioms optimal
#print axioms climb
end Geo.Basin.Tiny
