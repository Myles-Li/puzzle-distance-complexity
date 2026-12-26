-- SPDX-License-Identifier: MIT
-- 备用解由 t 和各辅助变量见证所有非末子句。通用位可以任意取值。
import LoopQForward
namespace LoopLock.Quant
open Network Sparse
open SAT (Truth Formula Raw Node Choice names)
open SAT.Node Network.Pin
variable {q : Nat} (cs : Raw) (b : Fin q → Bool)

def backupX : Truth := fun j =>
  match ownerAt cs q j with
  | some i => b i
  | none => defaultX (padded cs q) j

theorem backup_read : agrees cs b (backupX cs b) := by
  intro i
  simp [backupX,owner_key]

theorem backup_old (j : Nat) (h : (names (padded cs q)).length≤j) :
    backupX cs b j=defaultX (padded cs q) j := by
  unfold backupX
  cases e : ownerAt cs q j with
  | none => rfl
  | some i =>
    have v := key_lt cs i
    rw [(ownerAt_eq cs i).mp e] at v
    omega

theorem backup_good :
    Almost (form cs q) (backupX cs b) (defaultW (padded cs q)) (2*(padded cs q).length) := by
  have t := default_almost (padded cs q)
  refine ⟨?_,t.legal,t.missed,t.others⟩
  intro j hj h
  have k : (names (padded cs q)).length ≤ defaultW (padded cs q) j := by
    unfold defaultW slack aux
    split
    · omega
    split <;> omega
  rw [backup_old _ _ _ k]
  exact t.good j hj h

def fallbackList := fallback (form cs q) (backupX cs b) (defaultW (padded cs q))
  (2*(padded cs q).length)

def backupOrder := labels (whole cs q) (fallbackList cs b)

theorem backup_order : Order (pool cs q) (backupOrder cs b) :=
  labels_order (whole_ok cs q) (fallback_enum (backup_good cs b))

theorem backup_price :
    pieces (compiled (whole cs q) (cut cs true b)) (backupOrder cs b)=2 := by
  let z := padded cs q
  have g := backup_good cs b
  have h := q_through cs b (backup_read cs b) g.good (Nat.le_refl _)
  have sub : ∀ i, i ∈ ordered (form cs q) (backupX cs b) (defaultW z) → i∈whole cs q :=
    fun i m => ((whole_ok cs q).mem _).mpr
      (((fallback_enum g).mem _).mp (mem_cat.mpr (.inl m)))
  have miss : C (2*z.length) ∈ whole cs q := ((whole_ok cs q).mem _).mpr g.legal
  exact h.two sub miss (fun t => by have a := cut_sub cs t; simp [arc] at a)

end LoopLock.Quant
#print axioms LoopLock.Quant.backup_order
#print axioms LoopLock.Quant.backup_price

