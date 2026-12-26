-- SPDX-License-Identifier: MIT
-- 逐时钟证明等价；从任意合法字反推所有子句的见证文字。
import MDFTime
namespace MDFlow.Schema
open DirectedTRVB Port
variable {V C : Type}

def modes (v : V → Bool) (pick : C → Place) : Gate V C → Bool
  | .inl x => v x
  | .inr (c,false) => decide (pick c=.b)
  | .inr (c,true) => decide (pick c=.c)

theorem chooses (v : V → Bool) (pick : C → Place) (c : C) :
    selected (modes v pick) c=pick c := by
  cases g : pick c <;> simp [selected,first,modes,g]

variable (S : Schema V C)
def Feasible (b : Bool) : Prop :=
  ∃ v : V → Bool, v S.guard=b ∧ ∀ c, ∃ p, v (S.atSite c p)=S.neg c

variable [DecidableEq V] [DecidableEq C]

theorem timed (ρ : Gate V C → Bool) (c : C) :
    Before (clock c false) (clock c true) (S.word ρ) ↔ S.whenAt ρ c=S.neg c := by
  have d := (S.route ρ).clean
  have m := S.on_time ρ c
  have h : clock c (!(S.neg c)) ∈ S.middle ρ :=
    (S.ticks ρ).keep (S.mem_mid.mpr ⟨c,rfl⟩)
  rw [S.word_split] at d ⊢
  cases t : S.whenAt ρ c with
  | false =>
    rw [t] at m
    have o := (Before.join m h).right (S.track ρ true)
    cases z : S.neg c with
    | false => rw [z] at o; exact ⟨fun _ => rfl,fun _ => o⟩
    | true => rw [z] at o; exact ⟨fun a => False.elim (o.asymm d a),fun a => by cases a⟩
  | true =>
    rw [t] at m
    have p : clock c (!(S.neg c)) ∈ S.track ρ false ++ S.middle ρ := mem_plus.mpr (Or.inr h)
    have o := Before.join p m
    cases z : S.neg c with
    | true => rw [z] at o; exact ⟨fun _ => rfl,fun _ => o⟩
    | false => rw [z] at o; exact ⟨fun a => False.elim (o.asymm d a),fun a => by cases a⟩

theorem word_valid (ρ : Gate V C → Bool) :
    Valid S.net ρ (S.word ρ) ↔ ∀ c, S.whenAt ρ c=S.neg c := by
  refine ⟨fun h c => (S.timed ρ c).mp (h.test c), fun k => ?_⟩
  exact ⟨S.route ρ,(S.route ρ).clean,S.all_ports ρ,S.ordered ρ,
    fun c => (S.timed ρ c).mpr (k c)⟩

theorem solution (v : V → Bool) (pick : C → Place)
    (h : ∀ c, v (S.atSite c (pick c))=S.neg c) :
    Valid S.net (modes v pick) (S.word (modes v pick)) := by
  apply (S.word_valid _).mpr
  intro c
  rw [whenAt,chooses]
  exact h c

theorem possible (b : Bool) : Possible S.net b ↔ S.Feasible b := by
  constructor
  · rintro ⟨ρ,xs,d,w⟩
    have eq := d.route.unique (S.route ρ)
    subst xs
    exact ⟨fun v => ρ (.inl v),w, fun c => ⟨selected ρ c,(S.word_valid ρ).mp d c⟩⟩
  · rintro ⟨v,w,h⟩
    let pick := fun c => Classical.choose (h c)
    exact ⟨_,_,S.solution v pick (fun c => Classical.choose_spec (h c)),w⟩

#print axioms possible
end MDFlow.Schema
