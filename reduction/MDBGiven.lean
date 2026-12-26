-- SPDX-License-Identifier: MIT
import MDBIssued
import MDBPlus
import MDBExtraBill
import MDBTriple
/-!
在相同的三槽公式输入上生成两类盘。一类用于严格解计数和备用解最优性，
另一类附一条已知最短解，其余最短解与原满足赋值保数对应。
-/
namespace MDBudget.PriorityBoard
open MDFlow.Bip (Card)
open MDFlow.Bip.Source (n m satCount sat_card Satisfies)
open MDBudget.Match MDJoin
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 5000
variable {I J : Type} [DecidableEq I] [DecidableEq J]
    {f : FromTriple.Formula I J} (F : MDFlow.Triple I J)

theorem bare_ok (ok : Triple.Valid f) : Legal f none := by
  obtain ⟨G,rfl⟩ := ok
  exact allowed G none

theorem added_ok (ok : Triple.Valid f) :
    Legal (Extra.build f).val.1 (some (Extra.build f).val.2) := by
  obtain ⟨G,rfl⟩ := ok
  rw [(Extra.built G).1]
  exact allowed (Extra.add G) (some (Extra.encode G none))

def bare (f : FromTriple.Formula I J) (ok : Triple.Valid f) :=
  generate f none (bare_ok ok)

def withKnown (f : FromTriple.Formula I J) (ok : Triple.Valid f) : Bill Output.Result :=
  let w := Extra.build f
  let r := generate w.val.1 (some w.val.2) (added_ok ok)
  ⟨r.val,w.time+r.time+1⟩

def extendedCost (d r : Nat) := Extra.cap d r+cost (d+r+1) (d+4*r)+1

theorem interchange {p q : FromTriple.Formula I J} {x y : Priority.Witness I}
    (a : Legal p x) (b : Legal q y) (h : p=q) (r : x=y) :
    generate p x a=generate q y b := by
  subst q y
  rfl

theorem bare_result :
    let z := bare (FromTriple.encode F) (Triple.valid F)
    z.val=result F (spare F) ∧ z.time≤cost (n F) (m F) := reserved F

theorem known_result :
    let z := withKnown (FromTriple.encode F) (Triple.valid F)
    z.val=result (Extra.add F) (known F) ∧ z.time≤extendedCost (n F) (m F) := by
  have k := Extra.built F
  have h := Extra.forward F none trivial
  have t := assigned (Extra.add F) (Extra.encode F none) h.1
  have e := interchange (added_ok (Triple.valid F))
    (allowed (Extra.add F) (some (Extra.encode F none)))
    (congrArg Prod.fst k.1) (congrArg some (congrArg Prod.snd k.1))
  dsimp only [withKnown]
  rw [e]
  change _=result _ _ ∧ _≤_
  refine ⟨t.1,Nat.succ_le_succ (Nat.add_le_add k.2 ?_)⟩
  rw [←(Extra.sizes F).1,←(Extra.sizes F).2]
  exact t.2

#print axioms bare_result
#print axioms known_result
end MDBudget.PriorityBoard
