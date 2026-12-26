-- SPDX-License-Identifier: MIT
import MDVRender
import MDVBail
import MDFrame
/-!
给实际装配的门和导线统一一个显式翻译器。所有严格路径均由它输出。
放宽时仅切换到保底门的十步表，使用表内的一份局部词。
-/
namespace MDCalls
open MDFlow MDScene MDVisit MDJoin
namespace RouteBook
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
variable {T C X : Type} {w : Wire T C} {s : Split w X}
   {L : Layout s} [DecidableEq T] {guard : T} {mounts : Node T C X → Mount}

def write (L : Layout s) (guard : T) (mounts : Node T C X → Mount)
    (paid : Bool) : Units T C X → Word → List Word
  | .inl (.inl t), cs =>
    if paid=true ∧ t=guard then Guard.bail (mounts (.inl t)) cs
    else serve (mounts (.inl t)) (piece (C:=C) (X:=X) guard (.inl t)) cs
  | .inl g, cs => serve (mounts g) (piece guard g) cs
  | .inr i, _ => [roadWalk (L.outp i) (L.mid i) (L.inp (s.next i))]

theorem kind (guard : T) (g : Node T C X) : Kind (piece guard g) := by
  rcases g with (t|c|x)
  · by_cases h : t=guard <;> simp [piece,h,Kind]
  · exact .inr (.inr (.inl rfl))
  exact .inr (.inr (.inr rfl))

variable (en : DirectedTRVB.Enum (Units T C X)) (r : Ready L) (h : Installed L guard mounts)

theorem compiled : Tape.Compiler (figure en r h) (write L guard mounts false) := by
  intro i cs parts vis ok
  rcases i with (g|i)
  · have eq := serve_unique (mounts g) (kind guard g) vis ok
    rcases g with (t|c|x) <;> simpa only [write,Bool.false_eq_true,false_and,if_false] using eq
  exact Tape.road_unique (r.link i) (r.single i) vis ok

variable [DecidableEq C] [DecidableEq X]
  {cs : Log (Units T C X)} {paid : Bool}

def Allowed (D : Dock (Units T C X)) (guard : T) (paid : Bool) (cs : Log (Units T C X)) :=
  ∀ i, if paid=true ∧ i=Sum.inl (.inl guard) then Extra (D.part i) (select i cs)
    else Legal (D.part i) (select i cs)

def plans (L : Layout s) (guard : T) (mounts : Node T C X → Mount)
    (paid : Bool) (cs : Log (Units T C X)) :=
  Tape.table (write L guard mounts paid) cs


theorem checked (valid : Allowed (figure en r h) guard paid cs) :
    Tape.Attested (figure en r h) cs paid (.inl (.inl guard)) (plans L guard mounts paid cs) := by
  intro i
  have claim := valid i
  by_cases pay : paid=true ∧ i=Sum.inl (.inl guard)
  · rw [if_pos pay] at claim
    obtain ⟨rfl,rfl⟩ := pay
    simp only [figure_gate,mounted,piece,if_pos rfl] at claim
    have run := Guard.bail_ok (mounts (.inl guard)) claim
    simp only [plans,Tape.table,write,and_self,if_true,Dock.init,figure_gate,mounted,piece]
    exact ⟨run.1,run.2.1.2,run.2.2⟩
  rw [if_neg pay] at claim
  obtain ⟨parts,v,ok⟩ := claim
  have len := ((figure en r h).well i).valid_length ok
  have eq := compiled en r h i _ _ v ok
  have same : write L guard mounts paid i=write L guard mounts false i := by
    funext a
    rcases i with (t|c|x)|j
    · have ne : ¬(paid=true ∧ t=guard) := fun u => pay ⟨u.1,by rw [u.2]⟩
      simp [write,ne]
    · rfl
    · rfl
    · rfl
  rw [plans,Tape.table,same,←eq]
  obtain ⟨_,t,play,done⟩ := ok
  refine ⟨v,⟨t,relax play,done⟩,?_⟩
  rw [len]
  by_cases eq : Sum.inl (Sum.inl guard)=i
  · have no : paid≠true := fun p => pay ⟨p,eq.symm⟩
    rw [if_pos eq,if_neg no,Nat.add_zero];rfl
  rw [if_neg eq,Nat.add_zero];rfl


end RouteBook
end MDCalls
