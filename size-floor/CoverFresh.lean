-- SPDX-License-Identifier: MIT
-- 列中的格子互不相同。小规模固定表直接计算。
import CoverDefs
namespace Coverage
def Fresh {P : Type} : List P → Prop
  | [] => True
  | p :: l => p ∉ l ∧ Fresh l
instance freshDec {P : Type} [DecidableEq P] (l : List P) : Decidable (Fresh l) :=
  match l with
  | [] => isTrue True.intro
  | p :: xs => by
    change Decidable (p ∉ xs ∧ Fresh xs)
    letI := freshDec xs
    infer_instance
end Coverage
