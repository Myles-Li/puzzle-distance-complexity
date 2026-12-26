-- SPDX-License-Identifier: MIT
-- 从抽象访问顺序推回每个门允许的输入次序，同时给出反向提取所需的覆盖与先后判据。
import MDCallOrder

namespace MDCalls
open MDFlow MDScene MDVisit
variable {T C X : Type}

def booked (t : T) (b : Bool) : Mark T C X := .inl (.tap t b)
def returned (t : T) : Mark T C X := .inl (.back t)
def tick (c : C) (b : Bool) : Mark T C X := .inl (.clock c b)
def channel (x : X) (b : Bool) : Mark T C X := .inr (x,b)

def patterns (ρ : T → Bool) : Node T C X → List (List (Mark T C X))
  | .inl t =>
    let a := booked t (ρ t)
    let b := returned t
    let c := booked t (!(ρ t))
    [[a,b,c],[a,c,b],[c,a,b]]
  | .inr (.inl c) => [[tick c false,tick c true]]
  | .inr (.inr x) => [[channel x false,channel x true],[channel x true,channel x false]]

variable {ρ : T → Bool} {g : Node T C X} {xs : List (Mark T C X)} {i : Mark T C X}

theorem listed (mem : xs∈patterns ρ g) : i∈xs ↔ node i=g := by
  rw [← mem_ports]
  rcases g with (t|c|x)
  · cases eq : ρ t <;> simp [patterns,eq,booked,returned] at mem
    all_goals rcases mem with rfl|rfl|rfl <;> simp [ports,or_assoc,or_left_comm,or_comm]
  · simp [patterns] at mem
    subst xs
    rfl
  simp [patterns,channel] at mem
  rcases mem with rfl|rfl <;> simp [ports,or_comm]

theorem precedes {t : T} (mem : xs∈patterns ρ (.inl t)) :
    Before (booked t (ρ t)) (returned t) xs := by
  simp [patterns] at mem
  rcases mem with rfl|rfl|rfl
  · exact ⟨[],_,rfl,by simp⟩
  · exact ⟨[],_,rfl,by simp⟩
  exact ⟨[_],_,rfl,by simp⟩

theorem earlier {c : C} (mem : xs∈patterns ρ (.inr (.inl c))) :
    Before (tick c false) (tick c true) xs := by
  simp [patterns] at mem
  subst xs
  exact ⟨[],_,rfl,by simp⟩

variable [DecidableEq T] [DecidableEq C] [DecidableEq X]
  {w : Wire T C} {s : Split w X}

theorem all_ports (v : WideValid s ρ xs) (g : Node T C X) (i : Mark T C X) :
    i∈restrict g xs ↔ i∈ports g := by
  rw [mem_restrict,mem_ports]
  exact ⟨And.right,fun h => ⟨v.every _,h⟩⟩

theorem expected (v : WideValid s ρ xs) (g : Node T C X) : restrict g xs∈patterns ρ g := by
  have clean : Fresh (restrict g xs) := fresh_filter v.clean _
  have cover := all_ports v g
  rcases g with (t|c|x)
  · have order : Before (booked t (ρ t)) (returned t) (restrict (.inl t) xs) :=
      (pre_restrict (xs:=xs) (i:=booked t (ρ t)) (j:=returned t) rfl rfl).mpr (v.call t)
    have all (i) : i∈restrict (.inl t) xs ↔
        i=booked t (ρ t) ∨ i=returned t ∨ i=booked t (!(ρ t)) := by
      rw [cover]
      cases ρ t <;> simp [ports,booked,returned,or_assoc,or_left_comm,or_comm]
    have got := three (x:=booked t (ρ t)) (y:=returned t) (z:=booked t (!(ρ t)))
      (by simp [booked,returned]) (by simp [booked])
      (by simp [booked,returned]) clean all order
    simpa [patterns] using got
  · have order : Before (tick c false) (tick c true) (restrict (.inr (.inl c)) xs) :=
      (pre_restrict (xs:=xs) (i:=tick c false) (j:=tick c true) rfl rfl).mpr (v.test c)
    have got := ordered_two (x:=tick c false) (y:=tick c true)
      (by simp [tick]) clean (by intro i;rw [cover];simp [ports,tick]) order
    simpa [patterns] using got
  have got := two (x:=channel x false) (y:=channel x true)
    (by simp [channel]) clean (by intro i;rw [cover];simp [ports,channel])
  simpa [patterns] using got

#print axioms listed
#print axioms precedes
#print axioms earlier
#print axioms expected
theorem of_patterns (run : WideRun s.next ρ none xs)
    (words : ∀ g, restrict g xs∈patterns ρ g) : WideValid s ρ xs := by
  refine ⟨run,run.fresh,?_,?_,?_⟩
  · intro i
    exact (mem_restrict.mp ((listed (words (node i))).mpr rfl)).1
  · intro t
    exact (pre_restrict (xs:=xs) (i:=booked t (ρ t)) (j:=returned t) rfl rfl).mp
      (precedes (words (.inl t)))
  intro c
  exact (pre_restrict (xs:=xs) (i:=tick c false) (j:=tick c true) rfl rfl).mp
    (earlier (words (.inr (.inl c))))

#print axioms of_patterns

-- MARKER
end MDCalls
