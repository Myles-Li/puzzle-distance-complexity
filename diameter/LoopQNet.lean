-- SPDX-License-Identifier: MIT
-- 逐个通用赋值输出同一顶点表上的度四图。每个赋值都有同表的恰两段见证。
import LoopQNecessary
import LoopQBackup
import LoopQSound
namespace LoopLock.Quant
open Network Sparse Family
open SAT (Truth Formula Raw Node Choice Three)
open SAT.Node Network.Pin
variable {q : Nat} (cs : Raw)


theorem ends_apart (q : Nat) (i : Fin q) :
    (net cs q).dest i false ≠ (net cs q).dest i true := by
  intro h
  cases (dest_inj cs i i false true h).2

theorem hamilton_iff (x : Fin q → Bool) :
    Hamiltonian (net cs q).vs ((net cs q).edges x) ↔ Accept cs x := by
  unfold Hamiltonian
  simp only [ord_same,path_same]
  exact compile_iff cs x

theorem backup (x : Fin q → Bool) : Order (net cs q).vs (backupOrder cs x) ∧
    pieces ((net cs q).edges x) (backupOrder cs x)=2 := by
  refine ⟨(ord_same cs q _).mpr (backup_order cs x),?_⟩
  rw [pieces_same]
  exact backup_price cs x

theorem sound (q : Nat) {cs : Raw} (h : Three cs) : (net cs q).Sound := by
  refine ⟨ids_all,large cs q,target cs,graphs h,core_pin cs,necessary cs,?_⟩
  intro x
  exact ⟨backupOrder cs x,(backup cs x).1,Nat.le_of_eq (backup cs x).2⟩

theorem size_exact (q : Nat) :
    ((net cs q).vs.length : Int)=3*(3*slotsUsed (form cs q) (form cs q).vars+
      4*((form cs q).vars : Int)+((form cs q).clauses : Int)+1) := by
  rw [(whole_order cs q).len (pool_distinct cs q)]
  exact m_exact (padded cs q)

theorem size_base (q : Nat) :
    (net cs q).vs.length=(net cs q).base.length+q := by
  change (plain cs q ++ (ids q).map (pin cs)).length=(plain cs q).length+q
  rw [List.length_append,List.length_map,ids_len]

theorem nonempty (q : Nat) : 0 < (net cs q).vs.length := by
  rw [size_base]
  have t := large cs q
  omega

theorem cost_one (x : Fin q → Bool) :
    pc (net cs q).vs ((net cs q).edges x)=1 ↔ Accept cs x :=
  (pc_hamilton (whole_order cs q).diff (nonempty cs q)).trans (hamilton_iff cs x)

theorem cost_two (x : Fin q → Bool) :
    pc (net cs q).vs ((net cs q).edges x)=2 ↔ ¬ Accept cs x := by
  have d := (whole_order cs q).diff
  have u := pc_le d ((net cs q).edges x) (backup cs x).1
  rw [(backup cs x).2] at u
  obtain ⟨pi,h,e⟩ := pc_order d ((net cs q).edges x)
  have p := pieces_pos (pi:=pi) (by rw [h.len d]; exact nonempty cs q) ((net cs q).edges x)
  rw [←cost_one]
  omega

theorem uniform (q : Nat) :
    (∀ x : Fin q → Bool, Hamiltonian (net cs q).vs ((net cs q).edges x)) ↔
    ∀ x : Fin q → Bool, Accept cs x := by
  simp only [hamilton_iff]

end LoopLock.Quant
#print axioms LoopLock.Quant.ends_apart
#print axioms LoopLock.Quant.sound
#print axioms LoopLock.Quant.hamilton_iff
#print axioms LoopLock.Quant.cost_one
#print axioms LoopLock.Quant.cost_two
#print axioms LoopLock.Quant.uniform
#print axioms LoopLock.Quant.size_exact
#print axioms LoopLock.Quant.size_base

