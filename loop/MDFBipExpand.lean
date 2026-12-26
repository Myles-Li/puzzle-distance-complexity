-- SPDX-License-Identifier: MIT
-- 两趟主程序执行完所有顶点。每条边的时序门各出现两次。
import MDFBip
namespace MDFlow.Bip
open DirectedTRVB Port
variable {L R E : Type} [DecidableEq L] [DecidableEq R] [DecidableEq E]
  (G : Graph L R E) (ρ : Tap L R → Bool)

theorem child (t : Tap L R) :
    Depth (program G) 0 ((program G).code (some t)) := by
  intro i m
  cases i with
  | clock e b => exact ⟨e,b,rfl⟩
  | back _ => exact False.elim (code_back G _ _ m)
  | tap p b => rw [code_tap] at m; contradiction

def part (l : List (Event L R E)) := emit (program G) ρ 1 l
def word := part G ρ (main G)
def turn (b : Bool) := part G ρ (phase G b)
def ls (b : Bool) := part G ρ (left G b)
def rs (b : Bool) := part G ρ (right G b)
def guard (b : Bool) := part G ρ [tap none b]

theorem cut : word G ρ=turn G ρ false ++ turn G ρ true :=
  emit_cat _ _ _ _ _

theorem split (b : Bool) :
    turn G ρ b=guard G ρ b ++ (ls G ρ b ++ rs G ρ b) := by
  unfold turn ls rs guard part
  rw [phase_parts,emit_cat,emit_cat]

theorem whole : Expansion (program G) ρ (main G) (word G ρ) := by
  apply Depth.run (n:=1)
  intro i m
  rw [main,mem_plus,mem_phase,mem_phase] at m
  rcases m with ⟨t,rfl⟩|⟨t,rfl⟩ <;> exact Or.inr ⟨_,_,rfl,child G _⟩

theorem route : Route (net G).wire ρ (word G ρ) :=
  (whole G ρ).route (partition G)

theorem active (t : Tap L R) (b : Bool) : tap t b ∈ word G ρ := by
  apply (whole G ρ).keep
  cases b <;> simp [main,mem_plus,mem_phase]

theorem opened (t : Tap L R) :
    Before (tap t (ρ t)) (back t) (word G ρ) :=
  ((whole G ρ).opened (active G ρ t _)).1

theorem every (p : Event L R E) : p∈word G ρ := by
  cases p with
  | tap t b => exact active G ρ t b
  | back t => exact (opened G ρ t).second
  | clock e b =>
    cases b with
    | false =>
      apply ((whole G ρ).opened (active G ρ (some (.inl (G.fst e))) _)).2
      rw [code_clock]; rfl
    | true =>
      apply ((whole G ρ).opened (active G ρ (some (.inr (G.snd e))) _)).2
      rw [code_clock]; rfl

theorem hosted {A : Type} (xs : Enum A) (key : A → Tap L R) (x : A) (e : E) (z : Bool)
    (h : parent G (some (clock e z))=some (key x)) :
    clock e z ∈ part G ρ (xs.seq.map (fun y => tap (key y) (ρ (key x)))) := by
  let raw : List (Event L R E) := xs.seq.map (fun y => tap (key y) (ρ (key x)))
  have d : Expansion (program G) ρ raw (part G ρ raw) := by
    apply Depth.run (n:=1)
    intro p m
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp m
    exact Or.inr ⟨_,_,rfl,child G _⟩
  have v : tap (key x) (ρ (key x)) ∈ part G ρ raw :=
    d.keep (List.mem_map.mpr ⟨x,xs.every x,rfl⟩)
  apply (d.opened v).2
  exact (code_clock G _ e z).mpr h

theorem left_test (e : E) :
    clock e false ∈ ls G ρ (ρ (some (.inl (G.fst e)))) :=
  hosted G ρ G.left (fun x => some (.inl x)) (G.fst e) e false rfl

theorem right_test (e : E) :
    clock e true ∈ rs G ρ (ρ (some (.inr (G.snd e)))) :=
  hosted G ρ G.right (fun x => some (.inr x)) (G.snd e) e true rfl

#print axioms route
#print axioms every
end MDFlow.Bip
