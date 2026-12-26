-- SPDX-License-Identifier: MIT
-- 小例覆盖空公式、空子句、负整数变量名、重复文字及真、假赋值。
import MDFRecover
namespace MDFlow.Input.Examples

def sample : Raw := [[(1,true),(-8,false)],[(9,true)],[(1,false),(1,false),(-8,true)]]

theorem good : Three sample := by
  intro c h
  simp only [sample,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl <;> decide

theorem yes : accept sample (fun _ => true)=true := by
  apply (accepted good _).mpr
  intro c h
  simp only [sample,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact ⟨(1,true),by simp,rfl⟩
  · exact ⟨(9,true),by simp,rfl⟩
  · exact ⟨(-8,true),by simp,rfl⟩

theorem no : accept sample (fun _ => false)≠true := by
  intro a
  have h := (accepted good _).mp a
  obtain ⟨l,m,e⟩ := h [(9,true)] (by simp [sample])
  simp at m
  subst l
  contradiction

theorem empty_formula : Possible (net []) false := by
  apply (equivalent (by intro c h;cases h)).mpr
  exact ⟨fun _ => true,by intro c h;cases h⟩

theorem empty_clause : ¬ Possible (net [[]]) false := by
  intro a
  obtain ⟨ρ,xs,e,g⟩ := a
  obtain ⟨_,h,_⟩ := recover e g [] (by simp)
  contradiction

theorem sizes :
    taps sample=51 ∧ clocks sample=18 ∧ width sample=190 ∧
    (trace sample).length=189 ∧ (run sample (fun _ => true)).length=189 := by
  obtain ⟨t,c,w⟩ := exact_size sample
  have u : (names sample).length=6 := rfl
  have j : sample.length=3 := rfl
  have d := trace_size sample
  have h := valid_length (solution good ((accepted good _).mp yes)).1
  change (run sample (fun _ => true)).length=3*taps sample+2*clocks sample at h
  omega

#eval (accept sample (fun _ => true),accept sample (fun _ => false),
       accept [] (fun _ => true),accept [[]] (fun _ => true))
#eval ((trace sample).length,(run sample (fun _ => true)).length,
       (trace []).length,(trace [[]]).length)
#print axioms sizes
#print axioms empty_formula
#print axioms empty_clause
end MDFlow.Input.Examples
