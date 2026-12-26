-- SPDX-License-Identifier: MIT
-- 二部图上的一一计数构造。允许平行边、孤立点以及任一部为空。
import MDFEnums
import MDFSubdivision
namespace MDFlow.Bip
open DirectedTRVB Port MDScene

structure Graph (L R E : Type) where
  left : Enum L
  right : Enum R
  edges : Enum E
  fst : E → L
  snd : E → R

abbrev Set (L R : Type) := (L → Bool) × (R → Bool)
abbrev Tap (L R : Type) := Option (Sum L R)
abbrev Event (L R E : Type) := Port (Tap L R) E

variable {L R E : Type}

def modes (s : Set L R) : Tap L R → Bool
  | none => false
  | some (.inl x) => s.1 x
  | some (.inr y) => !s.2 y

def read (ρ : Tap L R → Bool) : Set L R :=
  (fun x => ρ (some (.inl x)),fun y => !ρ (some (.inr y)))

theorem read_modes (s : Set L R) : read (modes s)=s := by
  cases s; simp [read,modes]

theorem modes_read (ρ : Tap L R → Bool) (h : ρ none=false) : modes (read ρ)=ρ := by
  funext t
  rcases t with _|(x|y) <;> simp [read,modes,h]

def empty : Set L R := (fun _ => false,fun _ => false)

variable (G : Graph L R E)

def IsSet (s : Set L R) : Prop :=
  ∀ e,s.1 (G.fst e)=false ∨ s.2 (G.snd e)=false

theorem empty_set : IsSet G empty := fun _ => .inl rfl

def taps : Enum (Tap L R) := optional (union G.left G.right)
def phase (b : Bool) : List (Event L R E) := (taps G).seq.map (fun t => tap t b)
def main : List (Event L R E) := phase G false ++ phase G true
def left (b : Bool) : List (Event L R E) :=
  G.left.seq.map (fun x => tap (some (.inl x)) b)
def right (b : Bool) : List (Event L R E) :=
  G.right.seq.map (fun y => tap (some (.inr y)) b)

theorem phase_parts (b : Bool) :
    phase G b=[tap none b] ++ (left G b ++ right G b) := by
  simp [phase,taps,optional,union,left,right,List.map_append,List.map_map,Function.comp]
  rfl

theorem mem_phase {p : Event L R E} {b : Bool} :
    p ∈ phase G b ↔ ∃ t,tap t b=p := by
  simp [phase,List.mem_map,(taps G).every]

theorem main_clean : Apart (main G) := by
  have u : ∀ b,Apart (phase G b) := by
    intro b
    apply apart_image (taps G).clean
    intro t s e
    injection e
  refine apart_join (u false) (u true) ?_
  intro i h k
  obtain ⟨t,rfl⟩ := (mem_phase G).mp h
  obtain ⟨s,e⟩ := (mem_phase G).mp k
  cases e

def hosts : List (Event L R E) :=
  (double G.edges).seq.map (fun p => clock p.1 p.2)

theorem hosts_clean : Apart (hosts G) := by
  apply apart_image (double G.edges).clean
  rintro ⟨e,b⟩ ⟨u,z⟩ h
  cases h; rfl

theorem mem_hosts (e : E) (b : Bool) : clock e b∈hosts G :=
  List.mem_map.mpr ⟨(e,b),(double G.edges).every _,rfl⟩

def parent : Base (Tap L R) E → Option (Tap L R)
  | none | some (.tap _ _) => none
  | some (.back t) => some t
  | some (.clock e false) => some (some (.inl (G.fst e)))
  | some (.clock e true) => some (some (.inr (G.snd e)))

variable [DecidableEq L] [DecidableEq R] [DecidableEq E]

def program : Program (Tap L R) E where
  home := parent G
  code
    | none => main G
    | some t => (hosts G).filter (fun p => decide (parent G (some p)=some t))

theorem code_tap (k : Option (Tap L R)) (t : Tap L R) (b : Bool) :
    tap t b ∈ (program G).code k ↔ parent G (some (tap t b))=k := by
  cases k with
  | none => cases b <;> simp [program,main,mem_plus,mem_phase,parent]
  | some _ => simp [program,List.mem_filter,parent]

theorem code_back (k : Option (Tap L R)) (t : Tap L R) :
    back t ∉ (program G).code k := by
  cases k with
  | none => simp [program,main,mem_plus,mem_phase]
  | some _ => simp [program,List.mem_filter,hosts,List.mem_map]

theorem code_clock (k : Option (Tap L R)) (e : E) (b : Bool) :
    clock e b ∈ (program G).code k ↔ parent G (some (clock e b))=k := by
  cases k with
  | none => cases b <;> simp [program,main,mem_plus,mem_phase,parent]
  | some _ => simp [program,List.mem_filter,mem_hosts]

theorem partition : Partition (program G) := by
  constructor
  · intro k
    have a : Apart ((program G).code k) := by
      cases k with
      | none => exact main_clean G
      | some _ => exact apart_keep (hosts_clean G) _
    refine ⟨?_,apart_image a (fun _ _ => Option.some.inj)⟩
    intro h
    obtain ⟨p,m,w⟩ := List.mem_map.mp h
    cases k with
    | none => contradiction
    | some t =>
      change some p=some (back t) at w
      cases Option.some.inj w
      exact code_back G _ t m
  · intro p k
    change p∈(program G).block k ↔ parent G p=k
    rcases p with _|(_|_|_)
    · cases k <;> simp [Program.block,marker,parent]
    · cases k <;> simp [Program.block,marker,code_tap]
    · cases k <;> simp [Program.block,marker,parent,code_back]
    · cases k <;> simp [Program.block,marker,code_clock]

def net : Net (Tap L R) E :=
  (program G).install (partition G) (taps G) G.edges none

#print axioms partition
end MDFlow.Bip
