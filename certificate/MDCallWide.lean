-- SPDX-License-Identifier: MIT
-- 成对呼叫与只列入端口的 WideValid 之间双向翻译。每个呼叫的出端口由当地表确定。
import MDCallPatterns
namespace MDCalls
open MDFlow MDScene MDVisit
variable {T C X : Type} {w : Wire T C} {s : Split w X} {ρ : T → Bool}
  {u : Wide T C X → Wide T C X} {p : Wide T C X} {cs : Calls T C X}
  {xs : List (Mark T C X)} {g : Node T C X} {c : Call T C X}

theorem node_wideOut (ρ : T → Bool) (i : Mark T C X) : node (wideOut ρ i)=node i := by
  rcases i with ((⟨t,b⟩|t|⟨c,b⟩)|⟨x,b⟩)
  · by_cases eq : ρ t=b <;> simp [wideOut,out,node,eq]
  all_goals rfl

theorem mem_build : c∈build ρ xs ↔ c.1∈xs ∧ c.2=wideOut ρ c.1 := by
  constructor
  · intro mem
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp mem
    exact ⟨m,rfl⟩
  rintro ⟨m,eq⟩
  exact List.mem_map.mpr ⟨c.1,m,Prod.ext rfl eq.symm⟩

theorem build_matched (ρ : T → Bool) (xs : List (Mark T C X)) : Matched (build ρ xs) := by
  intro c m
  rw [(mem_build.mp m).2,node_wideOut]

theorem build_run (run : WideRun u ρ p xs) : Run u p (build ρ xs) := by
  induction run with
  | stop e => exact .stop e
  | step e _ ih => exact .step e ih

theorem Run.extract (run : Run u p cs) (outputs : ∀ c∈cs,c.2=wideOut ρ c.1) :
    WideRun u ρ p (cs.map Prod.fst) := by
  induction run with
  | stop e => exact .stop e
  | @step p i o cs e _ ih =>
    have eq : o=wideOut ρ i := outputs (i,o) (by simp)
    subst o
    exact .step e (ih (fun c mem => outputs _ (List.mem_cons_of_mem _ mem)))

variable [DecidableEq T] [DecidableEq C] [DecidableEq X]

def Script (ρ : T → Bool) (g : Node T C X) (cs : Calls T C X) :=
  ∃ ys,ys∈patterns ρ g ∧ project g cs=build ρ ys

theorem scripted (h : WideValid s ρ xs) (g : Node T C X) : Script ρ g (build ρ xs) :=
  ⟨_,expected h g,restrict_build _ _ _⟩

theorem from_script (run : Run s.next none cs) (scripts : ∀ g,Script ρ g cs) :
    WideValid s ρ (cs.map Prod.fst) := by
  apply of_patterns
  · apply run.extract
    intro c mem
    have m : c∈project (node c.1) cs := mem_project.mpr ⟨mem,rfl⟩
    obtain ⟨ys,_,eq⟩ := scripts (node c.1)
    rw [eq] at m
    exact (mem_build.mp m).2
  intro g
  obtain ⟨ys,m,eq⟩ := scripts g
  rwa [← in_project,eq,inputs]

theorem unique_outputs (scripts : ∀ g,Script ρ g cs) : cs=build ρ (cs.map Prod.fst) := by
  have outputs (c) (mem : c∈cs) : c.2=wideOut ρ c.1 := by
    have m : c∈project (node c.1) cs := mem_project.mpr ⟨mem,rfl⟩
    obtain ⟨ys,_,eq⟩ := scripts (node c.1)
    rw [eq] at m
    exact (mem_build.mp m).2
  rw [build,List.map_map]
  have same : cs.map id=cs.map (pair ρ ∘ Prod.fst) :=
    map_eq (fun c mem => Prod.ext rfl (outputs c mem))
  simpa only [List.map_id] using same

#print axioms node_wideOut
#print axioms build_matched
#print axioms build_run
#print axioms from_script
#print axioms unique_outputs
end MDCalls
