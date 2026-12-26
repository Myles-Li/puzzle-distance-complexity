-- SPDX-License-Identifier: MIT
import LoopLengthBound

/-!
四阶反例。第一张表为复原盘，另一张表只交换第一行左端两格。
九步走法证明第二张表可达。两张表的全部置换补全恰为这两张。
因此去掉同号或奇数阶条件，三格界不可延用。
-/
namespace LoopLock.EvenWitness
open Choice Odd PuzzleLogic
set_option maxRecDepth 2400
set_option maxHeartbeats 2200000

def first : Cell := (0,0)
def other : Cell := (0,1)
def exchange : Board := fun p => if p=first then other else if p=other then first else p
def witness : Word := [.V 2 true,.H 0 true,.V 2 false,.H 0 false,.H 0 false,
  .V 2 true,.H 0 true,.V 2 false,.H 0 true]

theorem legal : Legal 4 witness := by
  constructor <;> intro i b m <;> simp [witness] at m <;> omega

theorem reachable : Reaches 4 exchange witness := by
  rintro ⟨x,y⟩ hp
  simp only [inside] at hp
  have a : x=0 ∨ x=1 ∨ x=2 ∨ x=3 := by omega
  have b : y=0 ∨ y=1 ∨ y=2 ∨ y=3 := by omega
  rcases a with rfl|rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl|rfl <;> decide

theorem unchanged : Reaches 4 id [] := fun _ hp => canon_eq hp
theorem valid_left : BoardPerm 4 id := unchanged.perm (by decide)
theorem valid_right : BoardPerm 4 exchange := reachable.perm (by decide)
theorem invol (p : Cell) : exchange (exchange p)=p := by
  by_cases a : p=first
  · subst p; decide
  by_cases b : p=other
  · subst p; decide
  simp [exchange,a,b]

theorem distance : ThreeWay.differences 4 id exchange=2 := by decide

theorem first_ok : inside 4 first := by simp [inside,first]
theorem other_ok : inside 4 other := by simp [inside,other]

theorem only {A : Board} (h : Both 4 id exchange A) :
    Agrees 4 A id ∨ Agrees 4 A exchange := by
  rcases h.2 first first_ok with seed|seed
  · have next := h.pass first_ok other_ok (by decide) seed
    left
    intro p hp
    by_cases a : p=first
    · subst p; exact seed
    by_cases b : p=other
    · subst p; exact next
    simpa [exchange,a,b] using h.2 p hp
  have next := h.symm.pass first_ok other_ok (by decide) seed
  right
  intro p hp
  by_cases a : p=first
  · subst p; exact seed
  by_cases b : p=other
  · subst p; exact next
  simp [exchange,a,b]
  simpa [exchange,a,b] using h.2 p hp

theorem possible (A : Board) (h : Both 4 id exchange A) : Possible 4 A := by
  rcases only h with left|right
  · exact ⟨id,[],valid_left,⟨h.1,left⟩,unchanged⟩
  exact ⟨exchange,witness,valid_right,⟨h.1,
    fun p hp => (right _ (valid_right.valid _ hp)).trans (invol p)⟩,reachable⟩

theorem two : Number (Completions 4 id exchange) (2^1) := by
  have different : printTable 4 id≠printTable 4 exchange :=
    fun e => (show id first≠exchange first by decide) ((print_eq.mp e) _ first_ok)
  refine ⟨[printTable 4 id,printTable 4 exchange],⟨?_,?_⟩,rfl⟩
  · simp [Simple,different]
  intro t
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (rfl|rfl)
    · exact ⟨id,⟨valid_left,fun _ _ => .inl rfl⟩,rfl⟩
    exact ⟨exchange,⟨valid_right,fun _ _ => .inr rfl⟩,rfl⟩
  rintro ⟨A,h,rfl⟩
  exact (only h).imp print_eq.mpr print_eq.mpr

theorem counterexample :
    BoardPerm 4 id ∧ BoardPerm 4 exchange ∧
    (∀ A, Both 4 id exchange A → Possible 4 A) ∧
    Number (Completions 4 id exchange) (2^1) ∧
    ThreeWay.differences 4 id exchange=2 ∧
    ¬∃ k, ∀ A, Both 4 id exchange A → HasParity 4 k A := by
  refine ⟨valid_left,valid_right,possible,two,distance,?_⟩
  rintro ⟨k,h⟩
  have impossible := same_parity_minimum (by decide) valid_left valid_right h two
  rw [distance] at impossible
  omega

#print axioms legal
#print axioms reachable
#print axioms distance
#print axioms possible
#print axioms two
#print axioms counterexample

end LoopLock.EvenWitness
