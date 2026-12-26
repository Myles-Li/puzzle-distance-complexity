-- SPDX-License-Identifier: MIT
import Divider

/-!
单点划分。开关放在第一交口紧邻的单位边内，第一交口单占一侧，
其余全部粗格点在另一侧。不依赖沿管顺序或搜索可达集。
-/
namespace Coarse
open TileCharge

def Actual (a : Drawing) :=
  ∀ v, a.real v → ∀ q j, (a.fork v).pin q j → a.At (a.fork v).pos q j

structure Ends (a : Drawing) (g : Junction.Net) (j v w : Nat) : Prop where
  real : a.real v
  other : a.real w
  distinct : v ≠ w
  first : j ∈ g.legs v
  second : j ∈ g.legs w
  only : ∀ u, a.real u → j ∈ g.legs u → u = v ∨ u = w
  space : 0 < (a.fork v).pos.1 ∧ 0 < (a.fork v).pos.2

namespace Fork

def axis (t : Fork) (j : Nat) := decide (j = t.n ∨ j = t.s)
def high (t : Fork) (j : Nat) := decide (j = t.w ∨ j = t.n)
def base (t : Fork) (j : Nat) :=
  if j = t.w then westOf t.pos else if j = t.n then northOf t.pos else t.pos

def solo (t : Fork) (j v w : Nat) : Divider :=
  ⟨t.axis j,t.base j,fun p => if p = t.pos then t.high j else !(t.high j),
    fun i => if i = t.high j then v else w⟩

variable {t : Fork} {j v w : Nat} {p : Cell}

theorem pin_mem (h : t.pin p j) : j ∈ t.ids := by
  rcases h with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [ids]

theorem pick (uniq : Junction.distinct t.ids) (mem : j ∈ t.ids) (v w : Nat) :
    let s := t.solo j v w
    (t.pos = s.low ∧ t.pin s.high j ∧ t.high j = false) ∨
    (t.pos = s.high ∧ t.pin s.low j ∧ t.high j = true) := by
  simp [ids] at mem
  simp only [ids,Junction.distinct,List.mem_cons,not_or] at uniq
  obtain ⟨⟨we,wn,ws,_⟩,⟨en,es,_⟩,⟨ns,_⟩,_⟩ := uniq
  rcases mem with rfl | rfl | rfl | rfl <;>
    simp [solo,high,axis,base,pin,Divider.high,we,wn,ws,en,es,ns,
      Ne.symm we,Ne.symm wn,Ne.symm ws,Ne.symm en,Ne.symm es,Ne.symm ns,
      eastOf,southOf,westOf,northOf] <;> omega

theorem pin_single (uniq : Junction.distinct t.ids) {p q : Cell}
    (l : t.pin p j) (r : t.pin q j) : p = q := by
  simp only [ids,Junction.distinct,List.mem_cons,not_or] at uniq
  rcases l with ⟨rfl,eq⟩ | ⟨rfl,eq⟩ | ⟨rfl,eq⟩ | ⟨rfl,eq⟩ <;>
    rcases r with ⟨rfl,eq'⟩ | ⟨rfl,eq'⟩ | ⟨rfl,eq'⟩ | ⟨rfl,eq'⟩ <;>
    first | rfl | omega

theorem solo_space (space : 0 < t.pos.1 ∧ 0 < t.pos.2)
    (uniq : Junction.distinct t.ids) (mem : j ∈ t.ids) (v w : Nat) :
    let s := t.solo j v w
    0 < if s.axis then s.low.1 else s.low.2 := by
  simp [ids] at mem
  simp only [ids,Junction.distinct,List.mem_cons,not_or] at uniq
  obtain ⟨⟨we,wn,ws,_⟩,⟨en,es,_⟩,⟨ns,_⟩,_⟩ := uniq
  rcases mem with rfl | rfl | rfl | rfl <;>
    simp [solo,axis,base,we,wn,ws,en,es,ns,Ne.symm we,Ne.symm wn,Ne.symm ws,
      Ne.symm en,Ne.symm es,Ne.symm ns,westOf,northOf] <;> omega
end Fork


variable {a : Drawing} {P j v w : Nat} {Q : Bool → Nat} {g : Junction.Net}

def choose (a : Drawing) (j v w : Nat) := (a.fork v).solo j v w

theorem solo_divides (valid : Valid a P Q g) (actual : Actual a) (h : Ends a g j v w) :
    Divides a j (choose a j v w) := by
  let t := a.fork v
  let s := t.solo j v w
  have ids := valid.ids _ h.real
  have select := (valid.list _ h.real j).mp h.first
  have step := Fork.pick ids select v w
  have ne : s.low ≠ s.high := by
    intro eq
    have eq₁ := congrArg Prod.fst eq
    have eq₂ := congrArg Prod.snd eq
    unfold Divider.high at eq₁ eq₂
    cases e : s.axis <;> simp [e,eastOf,southOf] at eq₁ eq₂ <;> omega
  have endpoints : (t.pos = s.low ∧ t.pin s.high j ∧ t.high j = false) ∨
      (t.pos = s.high ∧ t.pin s.low j ∧ t.high j = true) := step
  have unique : ∀ q, a.At t.pos q j → (t.pos = s.low ∧ q = s.high) ∨
      (t.pos = s.high ∧ q = s.low) := by
    intro q wire
    have pin := valid.pin v h.real q j wire
    rcases endpoints with ⟨lo,head,_⟩ | ⟨hi,head,_⟩
    · exact .inl ⟨lo,Fork.pin_single ids pin head⟩
    exact .inr ⟨hi,Fork.pin_single ids pin head⟩
  change Divides a j s
  constructor
  · rcases endpoints with ⟨lo,head,_⟩ | ⟨hi,head,_⟩
    · rw [← lo]
      exact actual _ h.real _ _ head
    rw [← hi]
    exact Or.symm (actual _ h.real _ _ head)
  · change (if s.low = t.pos then t.high j else !(t.high j)) = false
    rcases endpoints with ⟨lo,_,eq⟩ | ⟨hi,_,eq⟩
    · rw [if_pos lo.symm,eq]
    rw [if_neg (fun he => ne (he.trans hi)),eq]
    rfl
  · change (if s.high = t.pos then t.high j else !(t.high j)) = true
    rcases endpoints with ⟨lo,_,eq⟩ | ⟨hi,_,eq⟩
    · rw [if_neg (fun he => ne (lo.symm.trans he.symm)),eq]
      rfl
    rw [if_pos hi.symm,eq]
  · intro p q wire
    by_cases left : p = t.pos
    · subst p
      exact .inr (unique _ wire)
    by_cases right : q = t.pos
    · subst q
      rcases unique p (Or.symm wire) with ⟨lo,hi⟩ | ⟨hi,lo⟩
      · exact .inr (.inr ⟨hi,lo⟩)
      exact .inr (.inl ⟨lo,hi⟩)
    exact .inl (by simp [s,Fork.solo,left,right])
  intro u real q wire
  have member := (valid.list u real j).mpr (Fork.pin_mem (valid.pin u real _ _ wire))
  rcases h.only u real member with eq | eq
  · subst u
    simp [s,t,Fork.solo]
  subst u
  have diff : (a.fork w).pos ≠ t.pos := fun e =>
    h.distinct (valid.unique v w h.real h.other e.symm)
  simp [s,Fork.solo,diff]

theorem solo_positive (valid : Valid a P Q g) (h : Ends a g j v w) :
    let s := choose a j v w
    0 < if s.axis then s.low.1 else s.low.2 :=
  Fork.solo_space h.space (valid.ids _ h.real)
    ((valid.list _ h.real j).mp h.first) v w

def label (a : Drawing) (j v : Nat) (other : Bool) :=
  if other then !((a.fork v).high j) else (a.fork v).high j

theorem solo_label (a : Drawing) (j v w : Nat) (other : Bool) :
    (choose a j v w).endId (label a j v other) = if other then w else v := by
  cases other <;> simp [choose,Fork.solo,label]

#print axioms solo_divides
#print axioms solo_positive
#print axioms solo_label

end Coarse
