/-
SPDX-License-Identifier: MIT
IDA* 的一轮深搜中，不同分支可以到达同一盘面，但走到它们的有序历史不能相同。
后继表本身不得重复列出同一个邻居。核实实际访问函数在失败时记录不重的历史。
-/
import NearTrials
import BasinTrace
open OptimalSearch OptimalSearch.AStar.Tie
namespace Geo.Near
set_option maxHeartbeats 1250000
variable {X : Type} {E : X → X → Prop} {s t x y : X} {next : X → List X}
  {H : X → Nat} {D L a b k r : Nat}
open OptimalSearch.IDAStar
variable {prune : Bool} {u v : Frame X} {log : List (Frame X)} {T : Nat}
  {xs ys : List X} {cut : Option Nat}

def book (v : Frame X) : List X := (v.x::v.past).reverse

theorem child_book (v : Frame X) (y : X) :
    book (child v y) = book v ++ [y] := by simp [book,child]

theorem disjoint_concat (d : Distinct xs) (f : Distinct ys)
    (sep : ∀ v, v∈xs → v∉ys) : Distinct (xs++ys) := by
  induction xs with
  | nil => exact f
  | cons a xs ih =>
    refine ⟨fun m => ?_,ih d.2 (fun v mv => sep _ (List.mem_cons_of_mem _ mv))⟩
    exact (mem_both _ _ _).mp m |>.elim d.1 (sep a (by simp))

def CleanBook (u : Frame X) (log : List (Frame X)) :=
  Distinct (log.map book) ∧ ∀ z∈log.map book, ∃ tail, z=book u++tail

def BranchBook (u : Frame X) (ys : List X) (log : List (Frame X)) :=
  Distinct (log.map book) ∧ ∀ z∈log.map book, ∃ y∈ys, ∃ tail, z=book u++(y::tail)

theorem forest_clean {visit : Frame X → Result X}
    (fresh : Distinct ys) (stop : forest visit (ys.map (child u))=.failed cut log)
    (each : ∀ y∈ys, ∀ b l, visit (child u y)=.failed b l → CleanBook (child u y) l) :
    BranchBook u ys log := by
  induction ys generalizing cut log with
  | nil =>
    simp [forest] at stop
    rw [←stop.2]
    exact ⟨True.intro,fun _ h => by cases h⟩
  | cons y ys ih =>
    rw [List.map_cons,forest] at stop
    cases e : visit (child u y) with
    | solved w l => simp [e] at stop
    | failed b l =>
      obtain ⟨freshL,left⟩ := each y (by simp) _ _ e
      cases f : forest visit (ys.map (child u)) with
      | solved w r => simp [e,f,merge] at stop
      | failed c r =>
        simp [e,f,merge] at stop
        rw [←stop.2]
        obtain ⟨freshR,right⟩ := ih fresh.2 f
          (fun v hv => each v (List.mem_cons_of_mem _ hv))
        have first (z) (m : z∈l.map book) : ∃ a, z=book u++(y::a) := by
          obtain ⟨a,h⟩ := left z m
          rw [child_book,List.append_assoc] at h
          exact ⟨a,h⟩
        unfold BranchBook
        rw [List.map_append]
        constructor
        · apply disjoint_concat freshL freshR
          intro z m p
          obtain ⟨a,s⟩ := first z m
          obtain ⟨x,hx,b,t⟩ := right z p
          have eq : y=x := (List.cons.inj (List.append_cancel_left (s.symm.trans t))).1
          exact fresh.1 (eq.symm ▸ hx)
        intro z m
        rcases (mem_both _ _ _).mp m with h|h
        · exact ⟨y,by simp,first z h⟩
        obtain ⟨x,hx,q⟩ := right z h
        exact ⟨x,List.mem_cons_of_mem _ hx,q⟩

variable [DecidableEq X]

theorem clean_visit (unique : ∀ x, Distinct (next x))
    {fuel : Nat} (failed : visit next H L T t prune fuel u=.failed cut log) :
    CleanBook u log := by
  induction fuel generalizing u cut log with
  | zero =>
    simp [visit] at failed
    rw [←failed.2]
    exact ⟨True.intro,fun _ h => by cases h⟩
  | succ fuel ih =>
    rw [visit] at failed
    split at failed
    · cases failed
      exact ⟨True.intro,fun _ h => by cases h⟩
    split at failed
    · contradiction
    cases e : forest (visit next H L T t prune fuel) (sons next prune u) with
    | solved w l => simp [e,prepend] at failed
    | failed b l =>
      rw [e] at failed
      cases failed
      obtain ⟨d,down⟩ := forest_clean (Basin.Ink.fresh_filter _ (unique u.x)) e
        (fun _ _ _ _ h => ih h)
      constructor
      · refine ⟨fun m => ?_,d⟩
        obtain ⟨x,_,a,eq⟩ := down _ m
        have := congrArg List.length eq
        simp at this
        omega
      intro z m
      rcases List.mem_cons.mp m with rfl|p
      · exact ⟨[],by simp⟩
      obtain ⟨x,_,a,eq⟩ := down z p
      exact ⟨x::a,eq⟩

#print axioms clean_visit
end Geo.Near

