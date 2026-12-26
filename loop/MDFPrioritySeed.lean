-- SPDX-License-Identifier: MIT
-- 从有序具名赋值表确定变量模式。空的已知赋值表和未提供赋值的保底模式分别表示。
import MDFPriorityReplay
namespace MDBudget.Priority
open MDFlow MDFlow.Bip.Source
variable {I J : Type} [DecidableEq I] [DecidableEq J]

abbrev Witness (I : Type) := Option (List (I × Bool))

def labels (F : MDFlow.Triple I J) : Option (I → Bool) → Witness I
  | none => none
  | some x => some (F.atoms.seq.map (fun i => (i,x i)))

def truth : Option (I → Bool) → MDFlow.Pivot I → Bool
  | none => MDFlow.Triple.safe
  | some x => MDFlow.Triple.manual x

def signed : Witness I → Pivot I → Bill Bool
  | none,p => .one (MDFlow.Triple.safe p)
  | some _,none => .one false
  | some table,some (i,b) =>
    let y := Bill.seek i false table
    ⟨!(decide (y.val=b)),y.time+1⟩

theorem signed_ok (F : MDFlow.Triple I J) (x : Option (I → Bool)) (p : Pivot I) :
    (signed (labels F x) p).val=truth x p ∧ (signed (labels F x) p).time≤n F+2 := by
  cases x with
  | none => exact ⟨rfl,by simp [labels,signed,Bill.one]⟩
  | some x =>
    rcases p with _|⟨i,b⟩
    · exact ⟨rfl,by simp [labels,signed,Bill.one]⟩
    let table := F.atoms.seq.map (fun z => (z,x z))
    have h : (Bill.seek i false table).val=x i := by
      refine Source.seek_agree _ _ _ _ (List.mem_map.mpr ⟨i,F.atoms.every i,rfl⟩) ?_
      intro v m
      obtain ⟨j,_,e⟩ := List.mem_map.mp m
      cases e
      rfl
    have t := Bill.seek_time i false table
    have d : table.length=n F := List.length_map _ _
    rw [d] at t
    dsimp only [labels,signed,truth,MDFlow.Triple.manual]
    exact ⟨by rw [show (Bill.seek i false _).val=x i from h],Nat.succ_le_succ t⟩

def seed (a : Witness I) : Control I J → Bill Bool
  | .inl p => signed a p
  | .inr _ => .one false

theorem seed_ok (F : MDFlow.Triple I J) (x : Option (I → Bool)) (t : Control I J) :
    (seed (labels F x) t).val=MDFlow.Priority.core (truth x) t ∧
    (seed (labels F x) t).time≤n F+2 := by
  cases t with
  | inl p => exact signed_ok F x p
  | inr _ => exact ⟨rfl,by simp [seed,Bill.one]⟩

abbrev Original (I J : Type) := Source.Data (Control I J) (Test I J)
abbrev Old (I J : Type) := MDFlow.Port (Control I J) (Test I J)

def initial (F : MDFlow.Triple I J) (x : Option (I → Bool)) :=
  F.schema.word (MDFlow.Priority.core (truth x))

theorem first_pass (F : MDFlow.Triple I J) (x : Option (I → Bool))
    {d : Original I J} (u : Source.Ready F.net [] d) :
    (replay d (seed (labels F x))).val=initial F x ∧
    (replay d (seed (labels F x))).time≤replayCost (Source.width F.net) (n F+2) :=
  replay_ok (g:=seed (labels F x)) (ρ:=MDFlow.Priority.core (truth x))
    u (fun t => (seed_ok F x t).1) (fun t => (seed_ok F x t).2)
    (F.schema.route _) (congrArg Nat.succ (MDFlow.Priority.width F.schema _))

#print axioms first_pass
end MDBudget.Priority
