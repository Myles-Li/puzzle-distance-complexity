-- SPDX-License-Identifier: MIT
import MDBBallot
/-!
每条最短解唯一对应一个输入。全部最短解正好有 2^v 条。
经过右下角附近指定横边的条数正好等于接受输入数。
-/
namespace MDBudget.Ballot
open MDFlow.Boolean MDJoin MDFlow.Bip
open MDBudget.PriorityBoard MDBudget.Match MDBudget.Passage
set_option maxHeartbeats 2200000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 5500
variable {I : Type} [DecidableEq I] {q : Nat} (D : Circuit I q) (h : D.Ordered)

theorem side_length :
    Match.side (box (form D))=136*(16*D.inputs.seq.length+37*q+31)+123 := by
  rw [fit,PriorityBoard.size,(sizes D).1,(sizes D).2]
  omega

theorem minimum : ground (box (form D)) :=
  (MDFlow.Parsimonious.law (form D)).minimum (forward D h (fun _ => false)).1

theorem shortest_count :
    Card (shortest (box (form D))) (2^D.inputs.seq.length) :=
  (MDFlow.Parsimonious.law (form D)).shortest_count
    (total D h) (forward D h (fun _ => false)).1

theorem truth (ds : List Arrow.Dir) (p : shortest (box (form D)) ds) (b : Bool) :
    uses (Match.side (box (form D))) b ds ↔ D.accepts (read (restore (form D) ds))=b := by
  let N := box (form D)
  let t : MDFlow.Control (V I q) (R q) := Marker.tag none
  have s := (prices (box (form D)) (minimum D h)).mp p
  have idx : MDGrid.tapIndex N t=2 := by
    change MDGrid.tapIndex (box (form D)) (Marker.tag none)=2
    rw [Marker.offset]
    have u : DirectedTRVB.pos (none : V I q) (form D).atoms.seq=0 := by
      change DirectedTRVB.pos none (none::D.triple.atoms.seq.map some)=0
      rw [DirectedTRVB.pos,if_pos rfl]
    rw [u]
  have ne : t≠N.guard := by
    change (Sum.inl (some (none,true)) : MDFlow.Control (V I q) (R q)) ≠ .inl none
    simp
  have z := (PriorityBoard.inverse (form D) ds s).1
  have k := congrFun (backward D h _ z) none
  rw [record] at k
  have eq : D.accepts (read (restore (form D) ds))=modes N ds t := by
    change (!D.accepts (read (restore (form D) ds)))=(!modes N ds t) at k
    exact Bool.not_inj k
  rw [eq]
  exact read_mode N t ne idx b ds s

theorem correspondence (x : I → Bool) :
    let ds := emit (form D) (record D x)
    shortest (box (form D)) ds ∧ read (restore (form D) ds)=x := by
  obtain ⟨p,g⟩ := forward D h x
  obtain ⟨t,e⟩ := direct (form D) _ p
  exact ⟨(prices _ (minimum D h)).mpr t,(congrArg read e).trans g⟩

theorem complete (ds : List Arrow.Dir) (p : shortest (box (form D)) ds) :
    emit (form D) (record D (read (restore (form D) ds)))=ds := by
  have s := (prices _ (minimum D h)).mp p
  obtain ⟨z,t⟩ := PriorityBoard.inverse (form D) ds s
  rw [backward D h _ z,t]

def selected (b : Bool) (ds : List Arrow.Dir) :=
  shortest (box (form D)) ds ∧ uses (Match.side (box (form D))) b ds

theorem filter {k : Nat} {b : Bool} (c : Card (fun x => D.accepts x=b) k) :
    Card (selected D b) k := by
  apply transfer c (fun x => emit (form D) (record D x)) (fun ds => read (restore (form D) ds))
  · intro x hx
    have t := correspondence D h x
    exact ⟨⟨t.1,(truth D h _ t.1 b).mpr (by rw [t.2,hx])⟩,t.2⟩
  intro ds p
  exact ⟨(truth D h ds p.1 b).mp p.2,complete D h ds p.1⟩

theorem passing : Card (selected D true) D.number := filter D h D.card

#print axioms shortest_count
#print axioms truth
#print axioms passing
end MDBudget.Ballot
