-- SPDX-License-Identifier: MIT
-- 在原始整数文字上枚举赋值。槽位次序、同名重复文字与未出现的声明均保留。
import MDFNamedDomain
namespace MDBudget.Named
open DirectedTRVB MDFlow MDFlow.Input MDFlow.Bip
set_option maxHeartbeats 650000
variable (s : Form)

def Satisfies (x : Name s → Bool) : Prop :=
  ∀ c∈s.rows,∃ a∈c,∃ i : Name s,i.val=a.1 ∧ x i=a.2

theorem direct (h : Well s) (x : Name s → Bool) :
    (source s h).Satisfied x ↔ Satisfies s x := by
  constructor
  · intro u c m
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp m
    obtain ⟨a,g,e⟩ := u j
    refine ⟨erase s a,?_,a.1,rfl,e⟩
    rw [←erase_lit s h j]
    exact List.mem_map.mpr ⟨a,g,rfl⟩
  · intro u j
    obtain ⟨a,m,⟨i,w⟩,eq,e⟩ := u _ (List.get_mem s.rows j.val j.isLt)
    rw [←erase_lit s h j] at m
    obtain ⟨⟨⟨k,t⟩,b⟩,g,rfl⟩ := List.mem_map.mp m
    change i=k at eq
    subst i
    exact ⟨_,g,e⟩

def test (x : Name s → Bool) : Bool :=
  s.rows.all (fun c => c.any (fun a => (listNames s).val.any
    (fun i => decide (i.val=a.1 ∧ x i=a.2))))

theorem test_ok (h : Well s) (x : Name s → Bool) : test s x=true ↔ Satisfies s x := by
  have all (i : Name s) : i∈(listNames s).val := (atoms s h).every i
  simp [test,List.all_eq_true,List.any_eq_true,all,Satisfies]

def number (h : Well s) := ((allBits (atoms s h)).seq.filter (test s)).length

theorem card (h : Well s) : Card (Satisfies s) (number s h) := by
  refine ⟨_,apart_keep (allBits (atoms s h)).clean (test s),?_,rfl⟩
  intro x
  simp [List.mem_filter,(allBits (atoms s h)).every,test_ok s h]

theorem same (h : Well s) : (source s h).number=number s h := by
  have t := (source s h).card
  have e : (source s h).Satisfied=Satisfies s :=
    funext (fun x => propext (direct s h x))
  rw [e] at t
  exact t.unique (card s h)

#print axioms direct
#print axioms same
end MDBudget.Named
