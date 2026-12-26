-- SPDX-License-Identifier: MIT
import MDBPlainPool
/-! 由每个宿主的程序写出闭合置换表。主程序也分配一个宿主。 -/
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



variable [DecidableEq I] [DecidableEq J]

theorem code_ok (k : Key I J) :
    (code (encode F) k).val=F.schema.program.code k ∧
    (code (encode F) k).time≤block (n F) (m F) ∧
    (code (encode F) k).val.length≤len (n F) (m F) := by
  cases k with
  | none => exact main_ok F
  | some t =>
    have a := pool_ok F
    have b := select_time t (pool (encode F)).val
    dsimp only [code,Bill.bind,block,len]
    exact ⟨by rw [a.1,select_ok F];rfl,by omega,by omega⟩

theorem table_ok (k : Key I J) :
    (table (encode F) k).val=F.schema.program.table k ∧
    (table (encode F) k).time+(table (encode F) k).val.length≤300*(n F+m F+1) := by
  obtain ⟨a,b,c⟩ := code_ok F k
  dsimp only [table]
  rw [(links_ok _ _ _).2.2,(links_ok _ _ _).1,(links_ok _ _ _).2.1,
      (map_ok _ _).1,(map_ok _ _).2,List.length_map]
  unfold block at b
  unfold len at c
  exact ⟨by rw [a];rfl,by omega⟩

def fee (d r : Nat) := 600*(d+r+1)+400*(d+r+1)*(6*d+2*r+2)

theorem wire_ok :
    (wire (encode F)).val=flatten F.schema.program F.schema.taps ∧
    (wire (encode F)).time≤fee (n F) (m F) := by
  obtain ⟨a,b⟩ := taps_ok F
  obtain ⟨u,v⟩ := optional_ok _ _ a
  have f : (fun k => (table (encode F) k).val)=F.schema.program.table :=
    funext (fun k => (table_ok F k).1)
  have s : (optional F.schema.taps).seq.length=6*n F+2*m F+2 := by
    rw [optional_size,(counts F).2.2]
  have z := collect_time (table (encode F)) (optional F.schema.taps).seq
      (300*(n F+m F+1)) (fun k _ => (table_ok F k).2)
  rw [s] at z
  rw [(counts F).2.2] at v
  have y := Nat.mul_le_mul_right (6*n F+2*m F+2)
    (show 300*(n F+m F+1)+2≤400*(n F+m F+1) by omega)
  dsimp only [wire,Bill.bind,fee]
  rw [u,v,collect_val,f]
  exact ⟨rfl,by omega⟩

theorem built :
    Source.Ready F.net [] (build (encode F)).val ∧
    (build (encode F)).time≤cap (n F) (m F) := by
  obtain ⟨a,b⟩ := taps_ok F
  obtain ⟨c,d⟩ := tests_ok F
  obtain ⟨u,v⟩ := wire_ok F
  unfold fee at v
  dsimp only [build,cap]
  refine ⟨⟨a,c,rfl,?_,?_,rfl⟩,by omega⟩
  · rw [u]
    exact flat_edge F.schema.partition F.schema.taps
  · rw [u]
    exact flat_size F.schema.partition F.schema.taps F.schema.tests

#print axioms built
end MDBudget.Plain
