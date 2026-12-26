-- SPDX-License-Identifier: MIT
-- 生成顺着所有变量、每个子句三个入口的主圈及逆置换。
import BosboomClause
import FiniteRing
namespace Bosboom
open ArcNet DirectedTRVB Marked Three Main Node

variable {X C : Type}

def triple (j : C) : List (C × Three) := [(j,a),(j,b),(j,c)]

theorem mem_triple (j : C) (z : C × Three) : z ∈ triple j ↔ z.1 = j := by
  rcases z with ⟨v,_|_|_⟩ <;> simp [triple]

def slots (cs : Enum C) : Enum (C × Three) where
  seq := gather triple cs.seq
  every z := mem_gather.mpr ⟨z.1,cs.every _,(mem_triple _ _).mpr rfl⟩
  clean := apart_gather cs.clean (fun z => some z.1) (by intro j; simp [triple,Apart])
    (fun j z hz => congrArg some ((mem_triple j z).mp hz))

def headVar (x : X) : Main X C := var x
def headSeg (z : C × Three) : Main X C := seg z.1 z.2

def spine (xs : Enum X) (cs : Enum C) : Enum (Main X C) where
  seq := xs.seq.map headVar ++ (slots cs).seq.map headSeg
  every := by
    intro z
    rw [mem_plus]
    cases z with
    | var x => exact Or.inl (List.mem_map.mpr ⟨x,xs.every x,rfl⟩)
    | seg j t => exact Or.inr (List.mem_map.mpr ⟨(j,t),(slots cs).every _,rfl⟩)
  clean := by
    refine apart_join (mapped xs.clean (fun {_ _} => Main.var.inj))
      (mapped (slots cs).clean ?_) ?_
    · intro x y h
      exact Prod.ext (Main.seg.inj h).1 (Main.seg.inj h).2
    · intro v m n
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
      obtain ⟨y,_,h⟩ := List.mem_map.mp n
      cases h

def vertices (xs : Enum X) (cs : Enum C) : Enum (Node X C) where
  seq := (spine xs cs).seq.map main ++ (slots cs).seq.map (fun z => aux z.1 z.2)
  every := by
    intro v
    rw [mem_plus]
    cases v with
    | main s => exact Or.inl (List.mem_map.mpr ⟨s,(spine xs cs).every s,rfl⟩)
    | aux j i => exact Or.inr (List.mem_map.mpr ⟨(j,i),(slots cs).every _,rfl⟩)
  clean := by
    refine apart_join (mapped (spine xs cs).clean (fun {_ _} => Node.main.inj))
      (mapped (slots cs).clean ?_) ?_
    · intro x y h
      exact Prod.ext (Node.aux.inj h).1 (Node.aux.inj h).2
    · intro v m n
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
      obtain ⟨y,_,h⟩ := List.mem_map.mp n
      cases h

theorem slots_len (cs : Enum C) : (slots cs).seq.length = 3 * cs.seq.length :=
  len_gather _ (fun _ => rfl)

theorem vertices_len (xs : Enum X) (cs : Enum C) :
    (vertices xs cs).seq.length = xs.seq.length + 6 * cs.seq.length := by
  simp only [vertices,spine,List.length_append,List.length_map,slots_len]
  omega

theorem constraints_len (F : Formula X C) (cs : Enum C) :
    (constraints F cs).length = 3 * cs.seq.length :=
  len_gather _ (fun _ => rfl)

variable [DecidableEq X] [DecidableEq C]

theorem next_slot (xs : Enum X) (cs : Enum C) (z : Main X C) (j : C)
    (i : Three) (hi : i = a ∨ i = b) :
    Ring.after (spine xs cs).seq z (seg j i) = seg j (succ i) := by
  have head (l : List X) (tail : List (Main X C)) :
      Ring.after (l.map headVar ++ tail) z (seg j i) = Ring.after tail z (seg j i) := by
    induction l with
    | nil => rfl
    | cons x l ih => simp [Ring.after,headVar] at ih ⊢; exact ih
  have rows (l : List C) (m : j ∈ l) :
      Ring.after ((gather triple l).map headSeg) z (seg j i) = seg j (succ i) := by
    induction l with
    | nil => contradiction
    | cons k l ih =>
      by_cases eq : j = k
      · subst k
        rcases hi with rfl | rfl <;> simp [gather,triple,headSeg,Ring.after,Ring.first,succ]
      · have res := ih ((List.mem_cons.mp m).resolve_left eq)
        simp [gather,triple,headSeg,Ring.after,eq] at res ⊢
        exact res
  rw [spine,head]
  exact rows _ (cs.every j)

def order (xs : Enum X) (cs : Enum C) (j₀ : C) : Order X C where
  next := Ring.next (spine xs cs) (seg j₀ a)
  prev := Ring.prev (spine xs cs) (seg j₀ a)
  left := Ring.inverse _ _
  right := Ring.onto _ _
  reach := Ring.reach _ _
  no_loop := Ring.deranged _ _ (seg j₀ a) (seg j₀ b) (by simp)
  ab j := next_slot xs cs _ j a (Or.inl rfl)
  bc j := next_slot xs cs _ j b (Or.inr rfl)

end Bosboom

