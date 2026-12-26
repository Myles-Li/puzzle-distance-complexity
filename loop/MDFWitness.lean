-- SPDX-License-Identifier: MIT
-- 给定原公式赋值，直接选择第一个可用位置并生成轨迹。
-- 模式检查只需遍历子句，构造函数不依赖非构造性的见证选择。
import MDFBridge
namespace MDFlow
namespace Schema
variable {V C : Type} (S : Schema V C)

def pick (v : V → Bool) (c : C) : Place :=
  if v (S.atSite c .a)=S.neg c then .a
  else if v (S.atSite c .b)=S.neg c then .b else .c

theorem pick_ok (v : V → Bool) (c : C) (h : ∃ p,v (S.atSite c p)=S.neg c) :
    v (S.atSite c (S.pick v c))=S.neg c := by
  unfold pick
  split
  · assumption
  split
  · assumption
  · obtain ⟨p,e⟩ := h
    cases p <;> first | contradiction | assumption

def check (ρ : Gate V C → Bool) :=
  S.tests.seq.all (fun c => decide (S.whenAt ρ c=S.neg c))

theorem check_ok [DecidableEq V] [DecidableEq C] (ρ : Gate V C → Bool) :
    S.check ρ=true ↔ Valid S.net ρ (S.word ρ) := by
  rw [S.word_valid,check,List.all_eq_true]
  simp [S.tests.every]

end Schema
namespace Input

def Holds (cs : Raw) (v : Int → Bool) : Prop :=
  ∀ c, c∈cs → ∃ l,l∈c ∧ v l.1=l.2

def manual (cs : Raw) (v : Int → Bool) :=
  Triple.manual (fill v (names cs))

def controls (cs : Raw) (v : Int → Bool) : T cs → Bool :=
  Schema.modes (manual cs v) ((triple cs).schema.pick (manual cs v))

def run (cs : Raw) (v : Int → Bool) := (triple cs).schema.word (controls cs v)

def accept (cs : Raw) (v : Int → Bool) : Bool :=
  (triple cs).schema.check (controls cs v)

theorem lifted {cs : Raw} (h : Three cs) {v : Int → Bool} (m : Holds cs v) (j : Row cs) :
    ∃ p, fill v (names cs) (literal cs j p).1=(literal cs j p).2 := by
  cases j with
  | none =>
    refine ⟨.a,?_⟩
    change fill v (names cs) (dummy cs)=true
    have t : (names cs).get? (names cs).length=none := List.get?_eq_none.mpr (Nat.le_refl _)
    simp [fill,dummy,t]
  | some j =>
    have u := List.get_mem cs j.val j.isLt
    obtain ⟨l,t,k⟩ := m _ u
    obtain ⟨p,w⟩ := padding (cs:=cs) (h _ u) t
    refine ⟨p,?_⟩
    change fill v (names cs) (padded cs (cs.get j) p).1=(padded cs (cs.get j) p).2
    rw [w]
    simp [encode,fill,accurate _ _ (present u t),k]

theorem solution {cs : Raw} (h : Three cs) {v : Int → Bool} (m : Holds cs v) :
    Valid (net cs) (controls cs v) (run cs v) ∧ controls cs v (net cs).guard=false := by
  refine ⟨(triple cs).schema.solution (manual cs v) ((triple cs).schema.pick (manual cs v)) ?_,rfl⟩
  intro c
  apply Schema.pick_ok
  cases c with
  | inl j =>
    obtain ⟨p,e⟩ := lifted h m j
    refine ⟨p,?_⟩
    change Triple.manual (fill v (names cs)) (some (literal cs j p))=false
    simp [Triple.manual,e]
  | inr q =>
    obtain ⟨i,b⟩ := q
    cases b <;> cases e : fill v (names cs) i
    · exact ⟨.a,by simp [Triple.schema,Triple.vertex,Triple.polarity,manual,Triple.manual,e]⟩
    · exact ⟨.b,by simp [Triple.schema,Triple.vertex,Triple.polarity,manual,Triple.manual,e]⟩
    · exact ⟨.b,by simp [Triple.schema,Triple.vertex,Triple.polarity,manual,Triple.manual,e]⟩
    · exact ⟨.a,by simp [Triple.schema,Triple.vertex,Triple.polarity,manual,Triple.manual,e]⟩

#print axioms solution
end Input
end MDFlow
