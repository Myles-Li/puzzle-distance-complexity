-- SPDX-License-Identifier: MIT
import MDBVoterBill
import MDDigits
/-!
指定无向边的多数判定。输入电路实表，输出显式数组和一条已知的严格解。
另引入按长度比较的独立算术定理，用于未给最短长度的上界。
-/
namespace MDBudget.Ballot
open MDFlow.Boolean MDFlow.Bip MDJoin MDBudget.Match MDBudget.PriorityBoard
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 5500
variable {I : Type} [DecidableEq I] {q : Nat} (D : Circuit I q) (h : D.Ordered)

def Sorted (t : FromCircuit.Table I q) := ∃ d,t=FromCircuit.encode d ∧ d.Ordered

theorem sorted : Sorted (FromCircuit.encode D) := ⟨D,rfl,h⟩

theorem legal {t : FromCircuit.Table I q} (u : Sorted t) :
    Legal (prepare t).val.1 (some (prepare t).val.2) := by
  obtain ⟨d,rfl,e⟩ := u
  rw [(prepared d e).1]
  exact allowed (form d) (some (record d (fun _ => false)))

def build (t : FromCircuit.Table I q) (u : Sorted t) : Bill Output.Result :=
  let w := prepare t
  let y := generate w.val.1 (some w.val.2) (legal u)
  ⟨y.val,w.time+y.time+1⟩

def report (t : FromCircuit.Table I q) (u : Sorted t) : Bill Puzzle :=
  (build t u).bind render

def knownWord := emit (form D) (record D (fun _ => false))
def span (v q : Nat) := 136*(16*v+37*q+31)+123
def ceiling (v q : Nat) := price v q+cost (v+q+1) (3*q+2)+1
def expense (v q : Nat) := ceiling v q+gridCost (span v q)+1

theorem built :
    let z := build (FromCircuit.encode D) (sorted D h)
    z.val=result (form D) (knownWord D) ∧ z.time≤ceiling D.inputs.seq.length q := by
  have k := prepared D h
  have x := forward D h (fun _ => false)
  have t := assigned (form D) _ x.1
  have e := interchange (legal (sorted D h))
    (allowed (form D) (some (record D (fun _ => false))))
    (congrArg Prod.fst k.1) (congrArg some (congrArg Prod.snd k.1))
  dsimp only [build]
  rw [e]
  change _=result _ _ ∧ _≤_
  refine ⟨t.1,Nat.succ_le_succ (Nat.add_le_add k.2 ?_)⟩
  rw [←(sizes D).1,←(sizes D).2]
  exact t.2

theorem printed_board :
    let z := report (FromCircuit.encode D) (sorted D h)
    z.val=puzzle (form D) (knownWord D) ∧ z.time≤expense D.inputs.seq.length q := by
  have k := built D h
  have w := render_ok (form D) (knownWord D)
  rw [side_length] at w
  dsimp only [report,Bill.bind]
  rw [k.1]
  exact ⟨w.1,Nat.succ_le_succ (Nat.add_le_add k.2 w.2)⟩

theorem verified_total :
    let F := form D
    Card (fun v => (Raster.accept (side (box F)) (cells F) none v).val=true)
      (2^D.inputs.seq.length) := by
  apply transfer (shortest_count D h) (List.map Test.bits) (List.map Test.symbol)
  · intro ds p
    rw [Raster.accepted (solid (box (form D))) (packed (form D)),List.map_map]
    have u := (prices _ (minimum D h)).mp p
    simpa [Function.comp_def,Test.bits_ok,strict,Raster.wanted,M] using u
  intro v p
  rw [Raster.accepted (solid (box (form D))) (packed (form D))] at p
  rw [List.map_map,prices _ (minimum D h)]
  simpa [Function.comp_def,Test.symbol_ok,strict,Raster.wanted,M] using p

theorem delivered :
    let z := report (FromCircuit.encode D) (sorted D h)
    let p := z.val
    p.n=span D.inputs.seq.length q ∧ p.cells.size=p.n*p.n ∧
    z.time≤expense D.inputs.seq.length q ∧
    (Raster.check p.n p.cells none p.steps).val=true ∧
    Card (fun v => (Raster.accept p.n p.cells none v).val=true) (2^D.inputs.seq.length) ∧
    Card (fun v => (Passage.accepts p.n p.cells true v).val=true) D.number := by
  have k := printed_board D h
  have e : (report (FromCircuit.encode D) (sorted D h)).val=
      puzzle (form D) (knownWord D) := k.1
  simp only [e,puzzle]
  have u := (direct (form D) _ (forward D h (fun _ => false)).1).1
  have g := solid (box (form D))
  have p := packed (form D)
  have good := (Raster.check_valid g p none (knownWord D)).1.mpr u
  exact ⟨side_length D,p.extent,k.2,good,verified_total D h,exact_count D h⟩

#print axioms printed_board
#print axioms verified_total
#print axioms delivered
#print axioms majority
#print axioms MDBudget.Digits.bounded
end MDBudget.Ballot
