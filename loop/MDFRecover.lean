-- SPDX-License-Identifier: MIT
-- 按模式读回原整数变量赋值；从合法轨迹恢复真文字。
import MDFWitness
namespace MDFlow.Input
variable {cs : Raw} {ρ : T cs → Bool} {xs : List (Port (T cs) (C cs))}

def read (cs : Raw) (ρ : T cs → Bool) (x : Int) : Bool :=
  !ρ (.inl (some (entry x (names cs),true)))

theorem witness (e : Valid (net cs) ρ xs) (c : C cs) :
    ∃ p, ρ (.inl ((triple cs).vertex c p))=Triple.polarity c := by
  have eq := e.route.unique ((triple cs).schema.route ρ)
  subst xs
  exact ⟨Schema.selected ρ c, ((triple cs).schema.word_valid ρ).mp e c⟩

theorem pair (e : Valid (net cs) ρ xs) (g : ρ (net cs).guard=false) (i : Atom cs) :
    ρ (.inl (some (i,false)))=(!ρ (.inl (some (i,true)))) := by
  change ρ (.inl none)=false at g
  obtain ⟨p,u⟩ := witness e (.inr (i,false))
  obtain ⟨q,w⟩ := witness e (.inr (i,true))
  cases p <;> cases q <;> simp [Triple.vertex,Triple.polarity,g] at u w <;> simp_all

theorem true_row (e : Valid (net cs) ρ xs) (g : ρ (net cs).guard=false) (j : Row cs) :
    ∃ p, (!ρ (.inl (some ((literal cs j p).1,true))))=(literal cs j p).2 := by
  obtain ⟨p,u⟩ := witness e (.inl j)
  refine ⟨p,?_⟩
  change ρ (.inl (some (literal cs j p)))=false at u
  cases z : literal cs j p with
  | mk i b =>
    rw [z] at u
    cases b with
    | false => rw [pair e g] at u; exact u
    | true => simp [u]

theorem recover (e : Valid (net cs) ρ xs) (g : ρ (net cs).guard=false) :
    Holds cs (read cs ρ) := by
  obtain ⟨_,d⟩ := true_row e g none
  change (!ρ (.inl (some (dummy cs,true))))=true at d
  intro c a
  obtain ⟨j,w⟩ := List.mem_iff_get.mp a
  obtain ⟨p,k⟩ := true_row e g (some j)
  change (!ρ (.inl (some ((padded cs (cs.get j) p).1,true))))=(padded cs (cs.get j) p).2 at k
  rw [w] at k
  cases c with
  | nil => cases p <;> simp [padded,d] at k
  | cons x xs =>
    obtain ⟨l,t,m⟩ := unpad cs x xs p
    rw [m] at k
    exact ⟨l,t,k⟩

theorem read_controls (v : Int → Bool) (x : Int) (h : x∈names cs) :
    read cs (controls cs v) x=v x := by
  simp [read,controls,Schema.modes,manual,Triple.manual,fill,accurate x _ h]

theorem accepted (h : Three cs) (v : Int → Bool) :
    accept cs v=true ↔ Holds cs v := by
  rw [accept,Schema.check_ok]
  constructor
  · intro a c m
    obtain ⟨l,t,k⟩ := recover (cs:=cs) (ρ:=controls cs v) a rfl _ m
    rw [read_controls v _ (present m t)] at k
    exact ⟨l,t,k⟩
  exact fun a => (solution h a).1

#print axioms recover
#print axioms accepted
end MDFlow.Input
