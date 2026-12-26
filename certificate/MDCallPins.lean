-- SPDX-License-Identifier: MIT
-- 物理入口、出口覆盖与反向查表。每个字母的入口与出口均取自实际安装后的单元。
import MDCalls
namespace MDCalls
open MDScene MDFlow MDVisit
variable {T C X : Type} {w : Wire T C} {s : Split w X}

def ports : Node T C X → List (Mark T C X)
  | .inl t => [.inl (.tap t false),.inl (.tap t true),.inl (.back t)]
  | .inr (.inl c) => [.inl (.clock c false),.inl (.clock c true)]
  | .inr (.inr x) => [.inr (x,false),.inr (x,true)]

theorem mem_ports {i : Mark T C X} {g : Node T C X} : i∈ports g ↔ node i=g := by
  rcases i with ((⟨t,b⟩|t|⟨c,b⟩)|⟨x,b⟩)
  all_goals try cases b
  all_goals rcases g with (u|d|z) <;> simp [ports,node]

variable [DecidableEq T] {guard : T} {mounts : Node T C X → Mount} {L : Layout s}
  {g : Node T C X} {i j : Mark T C X} {x : Cell}

theorem input_list (guard : T) (g : Node T C X) :
    (piece guard g).ins=(ports g).map (inPos guard) := by
  rcases g with (t|c|x)
  · by_cases b : t=guard <;> simp [piece,ports,inPos,b] <;> rfl
  · rfl
  rfl

theorem Installed.ins (h : Installed L guard mounts) :
    x∈(mounted guard mounts g).ins ↔ ∃ i,node i=g ∧ x=L.inp (some i) := by
  rw [mounted,Mount.install]
  dsimp only
  rw [input_list,List.map_map,List.mem_map]
  constructor
  · rintro ⟨i,mem,eq⟩
    have p := mem_ports.mp mem
    exact ⟨i,p,by rw [h.input,p];exact eq.symm⟩
  rintro ⟨i,p,eq⟩
  rw [h.input,p] at eq
  exact ⟨i,mem_ports.mpr p,eq.symm⟩

theorem output_list (guard : T) (g : Node T C X) :
    (piece guard g).outs=(ports g).map (outPos guard) := by
  rcases g with (t|c|x)
  · by_cases b : t=guard <;> simp [piece,ports,outPos,b] <;> rfl
  · rfl
  rfl

theorem Installed.outs (h : Installed L guard mounts) :
    x∈(mounted guard mounts g).outs ↔ ∃ i,node i=g ∧ x=L.outp (some i) := by
  rw [mounted,Mount.install]
  dsimp only
  rw [output_list,List.map_map,List.mem_map]
  constructor
  · rintro ⟨i,mem,eq⟩
    have p := mem_ports.mp mem
    exact ⟨i,p,by rw [h.output,p];exact eq.symm⟩
  rintro ⟨i,p,eq⟩
  rw [h.output,p] at eq
  exact ⟨i,mem_ports.mpr p,eq.symm⟩


theorem inPos_inj (same : node i=node j) (eq : inPos guard i=inPos guard j) : i=j := by
  rcases i with ((⟨t,b⟩|t|⟨c,b⟩)|⟨x,b⟩) <;>
    rcases j with ((⟨u,d⟩|u|⟨v,d⟩)|⟨y,d⟩) <;> simp [node] at same
  all_goals subst_vars
  all_goals try cases b
  all_goals try cases d
  all_goals first | rfl | simp [inPos,tapIn,tapOut,callOut,returnIn,clockIn,clockOut,crossIn,crossOut] at eq

theorem outPos_inj (same : node i=node j) (eq : outPos guard i=outPos guard j) : i=j := by
  rcases i with ((⟨t,b⟩|t|⟨c,b⟩)|⟨x,b⟩) <;>
    rcases j with ((⟨u,d⟩|u|⟨v,d⟩)|⟨y,d⟩) <;> simp [node] at same
  all_goals subst_vars
  all_goals try cases b
  all_goals try cases d
  all_goals first | rfl | simp [outPos,tapIn,tapOut,callOut,returnIn,clockIn,clockOut,crossIn,crossOut] at eq

variable [DecidableEq C] [DecidableEq X] {cs : Calls T C X} {c : Call T C X}

theorem mem_project : c∈project g cs ↔ c∈cs ∧ node c.1=g := by
  simp [project,List.mem_filter]

theorem map_eq {U V : Type} {xs : List U} {p q : U → V}
    (same : ∀ x ∈ xs,p x=q x) : xs.map p=xs.map q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,same _ (by simp),ih (fun y hy => same _ (List.mem_cons_of_mem _ hy))]

theorem Installed.local_eq (h : Installed L guard mounts) (matchup : Matched cs) (g : Node T C X) :
    localWord L g cs=(mounts g).map (rawWord guard g cs) := by
  unfold localWord actual Mount.map rawWord
  rw [List.map_map]
  apply map_eq
  intro c mem
  obtain ⟨hc,eq⟩ := mem_project.mp mem
  simp only [h.input,h.output,Function.comp_apply,Mount.pair,← matchup c hc,eq]

#print axioms Installed.ins
#print axioms Installed.outs
#print axioms Installed.local_eq
#print axioms inPos_inj
#print axioms outPos_inj

-- MARKER
end MDCalls
