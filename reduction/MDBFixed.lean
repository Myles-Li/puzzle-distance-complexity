-- SPDX-License-Identifier: MIT
import MDBPassage
import MDBReport
/-!
整盘的两条固定无向边，一条且仅一条出现在指定解中，另一条恰在其他所有最短解中出现。
两种计数分别为一和源问题的见证数。
-/
namespace MDBudget.Passage
open MDVisit MDJoin MDCalls MDFlow.Boolean
open MDFlow.Bip (Card)
open MDFlow.Bip.Source (n m satCount)
open MDBudget.PriorityBoard MDBudget.Match
set_option maxHeartbeats 2000000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 5200
variable {I J : Type} [DecidableEq I] [DecidableEq J] (F : MDFlow.Triple I J)

theorem picks (ds : List Arrow.Dir) (p : shortest (box (Extra.add F)) ds) :
    original F ds=none ↔ ds=known F := by
  constructor
  · intro h
    by_cases eq : ds=known F
    · exact eq
    obtain ⟨_,_,e,_⟩ := (bonus_inverse F).2 ds p eq
    rw [h] at e
    contradiction
  rintro rfl
  exact Marker.designated F

theorem selector (ds : List Arrow.Dir) :
    original F ds=none ↔ modes (box (Extra.add F)) ds (Marker.tag none)=false := by
  let u := restore (Extra.add F) ds
  let b := modes (box (Extra.add F)) ds (Marker.tag none)
  change (if !b then none else some (Extra.base u))=none ↔ b=false
  cases b <;> simp

theorem locate (ds : List Arrow.Dir) (p : shortest (box (Extra.add F)) ds) :
    let N := box (Extra.add F)
    (uses (side N) false ds ↔ ds=known F) ∧
    (uses (side N) true ds ↔ ds≠known F) := by
  let G := Extra.add F
  let N := box G
  let t : MDFlow.Control (Extra.Var I J) (Extra.Row I J) := Marker.tag none
  have s : strict N ds := (prices N ((MDFlow.Parsimonious.law G).minimum (Extra.forward F none trivial).1)).mp p
  have idx : MDGrid.tapIndex N t=2 := by
    change MDGrid.tapIndex (box (Extra.add F)) (Marker.tag none)=2
    rw [Marker.offset,Marker.initial]
  have ne : t≠N.guard := by
    change (Sum.inl (some (none,true)) : MDFlow.Control (Extra.Var I J) (Extra.Row I J)) ≠ .inl none
    simp
  have bit : modes N ds t=false ↔ ds=known F := (selector F ds).symm.trans (picks F ds p)
  have alt : modes N ds t=true ↔ modes N ds t≠false := by
    cases modes N ds t <;> decide
  exact ⟨(read_mode N t ne idx false ds s).trans bit,
    (read_mode N t ne idx true ds s).trans (alt.trans (not_congr bit))⟩

def tagged (b : Bool)
    (ds : List Arrow.Dir) :=
  let N := box (Extra.add F)
  shortest N ds ∧ uses (side N) b ds

theorem single : Card (tagged F false) 1 := by
  refine ⟨[known F],by simp [DirectedTRVB.Apart],?_,rfl⟩
  intro ds
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · intro h
    subst ds
    have k := (bonus_count F).1
    exact ⟨k,((locate F _ k).1).mpr rfl⟩
  exact fun h => ((locate F _ h.1).1).mp h.2

theorem count : Card (tagged F true) (satCount F) := by
  have t := bonus_count F
  have c := Raster.remove_one t.2.2.2.2.1 t.1
  have eq : tagged F true=
      (fun ds => shortest (box (Extra.add F)) ds ∧ ds≠known F) := by
    funext ds
    apply propext
    exact and_congr_right (fun h => (locate F ds h).2)
  rw [eq]
  exact c

theorem avoiding (b : Bool) (ds : List Arrow.Dir) :
    let N := box (Extra.add F)
    (shortest N ds ∧ ¬uses (side N) b ds) ↔ tagged F (!b) ds := by
  apply and_congr_right
  intro h
  have z := locate F ds h
  cases b
  · exact (not_congr z.1).trans z.2.symm
  exact (not_congr z.2).trans ((show (¬ds≠known F) ↔ ds=known F by simp).trans z.1.symm)

#print axioms locate
#print axioms single
#print axioms count
#print axioms avoiding
end MDBudget.Passage
