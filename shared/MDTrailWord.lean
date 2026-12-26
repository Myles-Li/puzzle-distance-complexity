-- SPDX-License-Identifier: MIT
-- 一条空格轨迹的首格、逐步经过的有向边表与末格。
import MDWell
namespace MDJoin
open MDVisit
inductive Trail : Cell → Word → Cell → Prop
  | nil {a} : Trail a [] a
  | cons {a b c w} (tail : Trail b w c) : Trail a ((a,b)::w) c

variable {a b c : Cell} {v w : Word}
theorem Trail.cat (p : Trail a v b) (q : Trail b w c) : Trail a (v++w) c := by
  induction p with
  | nil => exact q
  | cons _ ih => exact .cons (ih q)

theorem Trail.split (p : Trail a (v++w) c) : ∃ b, Trail a v b ∧ Trail b w c := by
  induction v generalizing a with
  | nil => exact ⟨a,.nil,p⟩
  | cons e v ih =>
    rw [List.cons_append] at p
    cases p with
    | cons p =>
      obtain ⟨b,first,last⟩ := ih p
      exact ⟨b,.cons first,last⟩
end MDJoin

