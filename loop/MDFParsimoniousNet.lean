-- SPDX-License-Identifier: MIT
-- 显式保数的三槽编译。原子名由输入表列出，未出现在原式中的原子也有自己的模式对。
import MDFPriorityWins
import MDFFormulaCount
namespace MDFlow.Priority
variable {V C : Type} (S : Schema V C) [DecidableEq V] [DecidableEq C]

def satisfies (v : V → Bool) := ∀ c, ∃ p,v (S.atSite c p)=S.neg c

theorem accept {v : V → Bool} (h : satisfies S v) :
    Valid (net S) (assigned S v) (word S (assigned S v)) := by
  refine (valid S _).mpr ⟨(S.word_valid _).mpr ?_,assigned_forced S v⟩
  intro c
  obtain ⟨p,m⟩ := h c
  exact wins S _ (assigned_forced S v) c p m

theorem read {ρ : Gate V C → Bool} {xs : List (New V C)}
    (h : Valid (net S) ρ xs) :
    satisfies S (vars ρ) ∧ assigned S (vars ρ)=ρ := by
  rw [unique S ρ h] at h
  obtain ⟨a,b⟩ := (valid S ρ).mp h
  exact ⟨fun c => ⟨Schema.selected ρ c,(S.word_valid ρ).mp a c⟩,(fixed S b).symm⟩

end MDFlow.Priority

namespace MDFlow.Parsimonious
open Priority
variable {I J : Type} (F : Triple I J)
def decode (_F : Triple I J) (ρ : Control I J → Bool) (i : I) :=
  !(vars ρ (some (i,true)))

theorem manual (x : I → Bool) :
    satisfies F.schema (Triple.manual x) ↔ Bip.Source.Satisfies F x := by
  constructor
  · intro h j
    obtain ⟨p,b⟩ := h (.inl j)
    refine ⟨p,?_⟩
    change Triple.manual x (some (F.lit j p))=false at b
    simp [Triple.manual] at b
    exact b
  · intro h c
    cases c with
    | inl j =>
      obtain ⟨p,e⟩ := h j
      exact ⟨p,by simp [Triple.schema,Triple.vertex,Triple.polarity,Triple.manual,e]⟩
    | inr q =>
      obtain ⟨i,b⟩ := q
      cases b <;> cases e : x i
      · exact ⟨.a,by simp [Triple.schema,Triple.vertex,Triple.polarity,Triple.manual,e]⟩
      · exact ⟨.b,by simp [Triple.schema,Triple.vertex,Triple.polarity,Triple.manual,e]⟩
      · exact ⟨.b,by simp [Triple.schema,Triple.vertex,Triple.polarity,Triple.manual,e]⟩
      · exact ⟨.a,by simp [Triple.schema,Triple.vertex,Triple.polarity,Triple.manual,e]⟩

theorem recover_vars {ρ : Control I J → Bool} (h : satisfies F.schema (vars ρ))
    (g : vars ρ none=false) : Triple.manual (decode F ρ)=vars ρ := by
  have opp (i : I) : vars ρ (some (i,false))=(!vars ρ (some (i,true))) := by
    obtain ⟨p,u⟩ := h (.inr (i,false))
    obtain ⟨q,w⟩ := h (.inr (i,true))
    cases p <;> cases q <;>
      simp [Triple.schema,Triple.vertex,Triple.polarity,g] at u w <;> simp_all
  funext z
  rcases z with _|⟨i,b⟩
  · exact g.symm
  · cases b <;> simp [Triple.manual,decode,opp]

variable [DecidableEq I] [DecidableEq J]

def encode (x : I → Bool) := assigned F.schema (Triple.manual x)
def play (x : I → Bool) := word F.schema (encode F x)
def safety := assigned F.schema Triple.safe
def rescue := word F.schema (safety F)

theorem forward {x : I → Bool} (h : Bip.Source.Satisfies F x) :
    Valid (net F.schema) (encode F x) (play F x) ∧
    encode F x (net F.schema).guard=false ∧ decode F (encode F x)=x := by
  refine ⟨accept F.schema ((manual F x).mpr h),rfl,?_⟩
  funext i
  simp [encode,decode,assigned_vars,Triple.manual]

theorem backward {ρ : Control I J → Bool}
    {ys : List (Port (Control I J) (Tests (Test I J)))}
    (h : Valid (net F.schema) ρ ys) (g : ρ (net F.schema).guard=false) :
    Bip.Source.Satisfies F (decode F ρ) ∧ encode F (decode F ρ)=ρ := by
  obtain ⟨a,b⟩ := Priority.read F.schema h
  have u := recover_vars F a g
  rw [←manual,encode,u]
  exact ⟨a,b⟩

theorem backup :
    Valid (net F.schema) (safety F) (rescue F) ∧ safety F (net F.schema).guard=true :=
  ⟨accept F.schema (fun c => ⟨Triple.witness c,F.safety c⟩),rfl⟩

theorem sizes :
    (net F.schema).taps.seq.length=6*F.atoms.seq.length+2*F.clauses.seq.length+1 ∧
    (net F.schema).clocks.seq.length=5*(F.clauses.seq.length+2*F.atoms.seq.length) := by
  obtain ⟨a,b⟩ := Priority.sizes F.schema
  rw [a,b,Schema.taps_size]
  simp only [Triple.schema,union_size,optional_size,double_size]
  exact ⟨by omega,trivial⟩

#print axioms forward
#print axioms backward
#print axioms backup
#print axioms sizes
end MDFlow.Parsimonious
