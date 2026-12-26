-- SPDX-License-Identifier: MIT
-- 主线与全部子程序组成有根环表的划分。
import MDFSchema
namespace MDFlow.Schema
open DirectedTRVB Port MDScene
variable {V C : Type} (S : Schema V C) [DecidableEq V] [DecidableEq C]

theorem return_absent (k : Option (Gate V C)) (t : Gate V C) :
    back t ∉ S.program.code k := by
  cases k with
  | none => simp [program,root,mem_plus,S.mem_staff,S.mem_mid]
  | some t => simp [program,List.mem_filter,S.mem_pool,extra]

theorem tap_code (k : Option (Gate V C)) (t : Gate V C) (b : Bool) :
    tap t b ∈ S.program.code k ↔ S.home (some (tap t b))=k := by
  cases k with
  | none =>
    cases t with
    | inl v =>
      cases b <;> simp [program,root,mem_plus,S.mem_staff,S.mem_mid,home]
    | inr q =>
      obtain ⟨c,z⟩ := q
      cases z <;> cases b <;> simp [program,root,mem_plus,S.mem_staff,S.mem_mid,home]
  | some u =>
    cases t with
    | inl v => simp [program,List.mem_filter,home]
    | inr q =>
      have h : tap (.inr q) b ∈ S.pool := by
        obtain ⟨c,z⟩ := q
        refine S.mem_pool.mpr ⟨c,?_⟩
        cases z <;> cases b <;> simp [extra]
      simp [program,List.mem_filter,h]

theorem clock_code (k : Option (Gate V C)) (c : C) (b : Bool) :
    clock c b ∈ S.program.code k ↔ S.home (some (clock c b))=k := by
  cases k with
  | none =>
    cases h : S.neg c <;> cases b <;> simp [program,root,mem_plus,S.mem_staff,S.mem_mid,home,h]
  | some t =>
    by_cases h : S.neg c=b
    · have m : clock c b ∈ S.pool := S.mem_pool.mpr ⟨c,by simp [extra,h]⟩
      simp [program,List.mem_filter,m]
    · simp [program,List.mem_filter,home,h]

theorem partition : Partition S.program := by
  constructor
  · intro k
    have d : Apart (S.program.code k) := by
      cases k with
      | none => exact S.root_clean
      | some _ => exact apart_keep S.pool_clean _
    refine ⟨?_,apart_image d (fun _ _ => Option.some.inj)⟩
    intro h
    obtain ⟨p,m,hp⟩ := List.mem_map.mp h
    cases k with
    | none => contradiction
    | some t =>
      change some p=some (back t) at hp
      cases Option.some.inj hp
      exact S.return_absent _ t m
  · intro p k
    change p∈S.program.block k ↔ S.home p=k
    cases p with
    | none => cases k <;> simp [Program.block,marker,home]
    | some i =>
      cases i with
      | back t => cases k <;> simp [Program.block,marker,home,S.return_absent]
      | tap t b => cases k <;> simp [Program.block,marker,S.tap_code]
      | clock c b => cases k <;> simp [Program.block,marker,S.clock_code]

def net : Net (Gate V C) C :=
  S.program.install S.partition S.taps S.tests (.inl S.guard)

#print axioms partition
end MDFlow.Schema
