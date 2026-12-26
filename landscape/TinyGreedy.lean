/-
SPDX-License-Identifier: MIT
只错三张牌的极小盘上，曼哈顿和贪心的最坏与最好平局次序都有相同的对数级别。
沿已知低峰解寻找第一个尚未展开的点，给出所有实际展开点的统一分数上界。
-/
import TinyBarrier
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
open Geo.Basin.Mark
namespace Geo.Basin.Tiny
set_option maxHeartbeats 1350000
variable {n k l r p R : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}


variable {C E : List (Normal n)}

theorem cheap_pending (p : Under n R s k y) (outside : y∉C) :
    ∃ z, Front.Pending s C z ∧ score n z<R := by
  induction p with
  | start low => exact ⟨s,⟨outside,.inl rfl⟩,low⟩
  | @step _ u v _ edge low ih =>
    by_cases old : u∈C
    · exact ⟨v,⟨outside,.inr ⟨u,old,edge⟩⟩,low⟩
    exact ih old

theorem all_cheap (p : Under n R s k (rowGoal n)) (q : Front.Run s [] C) :
    ∀ z, z∈C → score n z<R := by
  induction q with
  | stay => intro _ h; contradiction
  | push prior _ pick ih =>
    intro z mem
    rcases List.mem_cons.mp mem with eq|old
    · obtain ⟨u,m,cheap⟩ := cheap_pending p prior.clean.2
      subst z
      exact Nat.lt_of_le_of_lt (pick.2 _ m) cheap
    exact ih _ old

theorem budget (ok : Filled n s) (p : Under n R s k (rowGoal n)) (q : Front.Run s [] C) :
    C.length≤mass n R := by
  have gt := walk_full ok p.path
  have ex (i : Fin C.length) : ∃ t, Index (rowGoal n) (C.get i) R t := by
    have full := q.full ok _ (List.get_mem C i.val i.isLt)
    obtain ⟨t,g⟩ := Ink.ticket gt full rfl (Nat.zero_le _)
    exact ⟨_,_,t,all_cheap p q _ (List.get_mem C i.val i.isLt),g,rfl⟩
  let f := fun i => Classical.choose (ex i)
  have hf (i) : Index (rowGoal n) (C.get i) R (f i) := Classical.choose_spec (ex i)
  apply Ink.distinct_bound f (fun i => (hf i).small)
  intro i j eq
  exact Front.get_unique q.clean.1 i j (Index.inj gt
    (q.full ok _ (List.get_mem C i.val i.isLt))
    (q.full ok _ (List.get_mem C j.val j.isLt)) (hf i) (eq.symm ▸ hf j))

theorem cap (big : 3≤n) (q : Front.Run (tiny n) [] C) : C.length≤mass n (2*n+1) := by
  have low := bounded big
  rw [four big,show 4+D n+1=2*n+1 by unfold D;omega] at low
  exact budget (solved big).1 low q

theorem over (big : 16≤n) (q : Front.Run (tiny n) [] C)
    (done : Improve.Done (tiny n) C) :
    (n/16)^(n/16)<C.length := by
  have size : 3≤n := by omega
  have safe : Front.AllLow (tiny n) (tiny n) (D n) (D n) [] := by
    intro y pending low
    have same := pending.2.resolve_right (by simp)
    subst y
    exact ⟨0,.start low⟩
  have cross : Front.Crossed (tiny n) (tiny n) (D n) (D n) [] C := by
    rcases Front.either_side (.inl rfl) (Nat.le_refl _) safe q with yes|⟨continuing,_⟩
    · exact yes
    obtain ⟨y,seen,lower⟩ := done
    obtain ⟨_,path⟩ := continuing y seen (by omega)
    exact False.elim (strict size lower path)
  obtain ⟨E,z,_,_,_,post,_,_,cover⟩ := cross
  have many := volume (p:=n/16) (R:=D n) (solved size).1 (corner size)
    (by omega) (by omega) (by unfold D;omega)
  have lower := Front.many many cover
  have monotone {C E : List (Normal n)} (r : Front.Run (tiny n) C E) : C.length≤E.length := by
    induction r with
    | stay => exact Nat.le_refl _
    | push _ _ _ ih => rw [List.length_cons];omega
  have le := monotone post
  rw [List.length_cons] at le
  omega

theorem greedy (big : 16≤n) :
    (∃ C, Front.Run (tiny n) [] C ∧ Front.Done (tiny n) C) ∧
    (∀ C, Front.Run (tiny n) [] C → Front.Done (tiny n) C →
      Distinct C ∧ (n/16)^(n/16)<C.length ∧ C.length≤mass n (2*n+1)) ∧
    (∃ C, Improve.Run (tiny n) [] C ∧ Improve.Done (tiny n) C) ∧
    (∀ C, Improve.Run (tiny n) [] C → Improve.Done (tiny n) C →
      Distinct C ∧ (n/16)^(n/16)<C.length ∧ C.length≤mass n (2*n+1)) := by
  have size : 3≤n := by omega
  have pos : 0<score n (tiny n) := by rw [four size];decide
  refine ⟨Front.complete (solved size) .stay,?_,Improve.complete (solved size) pos .stay,?_⟩
  · intro C q done
    exact ⟨q.clean.1,over big q ⟨_,done,by rw [zero_score];exact pos⟩,cap size q⟩
  intro C q done
  have u := q.usual pos
  exact ⟨u.clean.1,over big u done,cap size u⟩

#print axioms budget
#print axioms greedy
end Geo.Basin.Tiny
