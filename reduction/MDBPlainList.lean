-- SPDX-License-Identifier: MIT
import MDBPlainBuild
/-! 三类索引和主程序的值与费用，适用于含零个变量或子句的空表。 -/
namespace MDBudget.Plain
open MDFlow MDScene DirectedTRVB Port
open MDBudget.Input (mapB map_ok doubleB double_ok optionalB optional_ok unionB union_ok
  collect collect_val collect_time linksB links_ok flatten flat_size flat_edge)
open MDBudget.FromTriple (Formula encode catP catP_ok)
open MDFlow.Bip.Source (n m)
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1700000
set_option maxRecDepth 5600
variable {I J : Type} (F : MDFlow.Triple I J)

theorem counts :
    F.schema.vars.seq.length=2*n F+1 ∧
    F.schema.tests.seq.length=m F+2*n F ∧
    F.schema.taps.seq.length=6*n F+2*m F+1 := by
  rw [Schema.taps_size]
  simp only [Triple.schema,optional_size,union_size,double_size,n,m]
  exact ⟨trivial,trivial,by omega⟩

theorem signed_ok :
    (signed (encode F)).val=(double F.atoms).seq ∧
    (signed (encode F)).time≤5*n F+3 := by
  have h := double_ok (.one F.atoms.seq) F.atoms rfl
  refine ⟨h.1,Nat.le_trans h.2 ?_⟩
  simp only [Bill.one,n];omega

theorem pivots_ok :
    (pivots (encode F)).val=F.schema.vars.seq ∧
    (pivots (encode F)).time≤9*n F+5 := by
  have h := signed_ok F
  obtain ⟨u,t⟩ := optional_ok _ _ h.1
  rw [double_size] at t
  change _= _+2*(2*n F)+2 at t
  rw [pivots]
  exact ⟨u,by omega⟩

theorem tests_ok :
    (tests (encode F)).val=F.schema.tests.seq ∧
    (tests (encode F)).time≤9*n F+5*m F+8 := by
  have m₁ := map_ok Prod.fst (encode F).clauses
  have k : (mapB Prod.fst (encode F).clauses).val=F.clauses.seq := by
    rw [m₁.1]
    simp [FromTriple.encode,List.map_map,Function.comp_def,FromTriple.row]
  have h := signed_ok F
  obtain ⟨u,t⟩ := union_ok _ _ _ _ k h.1
  rw [m₁.2,FromTriple.rowLen,double_size] at t
  change _=2*m F+1+_+3*m F+2*(2*n F)+4 at t
  rw [tests]
  exact ⟨u,by omega⟩

theorem taps_ok :
    (taps (encode F)).val=F.schema.taps.seq ∧
    (taps (encode F)).time≤42*n F+14*m F+22 := by
  have a := pivots_ok F
  have b := tests_ok F
  obtain ⟨z,r⟩ := double_ok _ _ b.1
  obtain ⟨u,t⟩ := union_ok _ _ _ _ a.1 z
  rw [double_size,(counts F).1,(counts F).2.1] at t
  rw [(counts F).2.1] at r
  rw [taps]
  exact ⟨u,by omega⟩

def block (d r : Nat) := 200*(d+r+1)
def len (d r : Nat) := 10*(d+r+1)

theorem main_ok :
    (main (encode F)).val=F.schema.root ∧
    (main (encode F)).time≤block (n F) (m F) ∧
    (main (encode F)).val.length≤len (n F) (m F) := by
  have a := pivots_ok F
  have b := tests_ok F
  simp only [main,(catP_ok _ _).1,(catP_ok _ _).2,(map_ok _ _).1,(map_ok _ _).2,
    List.length_map,List.length_append,a.1,b.1,(counts F).1,(counts F).2.1,block,len]
  exact ⟨rfl,by omega,by omega⟩

#print axioms counts
#print axioms main_ok
end MDBudget.Plain
