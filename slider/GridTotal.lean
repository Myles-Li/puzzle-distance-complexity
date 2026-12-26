-- SPDX-License-Identifier: MIT
import GridSite
import RunReach
import HammingCommon

/-!
即使布尔关系无满足赋值，输入盘也都能还原。因而逐格二选一补全
无需可达性附加条件，最短距离查询的阈值语义对无解实例仍然成立。
-/
namespace Grid
open Physical TileCharge PuzzleLogic SwitchCost Upper.Forge
variable {m n : Nat} {k : Kit} {w : Wires m} {β : Pos n} {d : RootPlan} {A : Board n}

def rescue (n : Nat) := 704*n*(n*n)

theorem rescue_bound (st : RootStatic d β A) : 1408*(n+n)*d.marks.length ≤ rescue n := by
  have h := Nat.mul_le_mul_left (704*n) (area st)
  rw [← Nat.mul_assoc] at h
  have eq : 1408*(n+n) = 704*n*4 := by omega
  rw [eq]
  exact h

structure Complete (p : Panel m) : Prop where
  small : Local p
  all : ∀ z, Within (physical p.blank) (p.board z) (rescue p.side)

theorem Family.complete (a : Family w k n) (home : emb β = corner0) (width : m ≤ k.M) :
    Complete (a.panel home) := by
  refine ⟨⟨a.simple_budget home width,a.displacement home⟩,?_⟩
  intro z
  have large : 5 ≤ n := by have := allowance a.spec; omega
  obtain ⟨qs,path,len⟩ := Sync.solvable large (a.static home z) (a.cover z)
  have bound := Nat.le_trans len (rescue_bound (a.static home z))
  refine ⟨_,turn_solve path,?_⟩
  simpa [physical] using bound

#print axioms Family.complete

namespace Complete
variable {p : Panel m} {Y : Type} {R : Bits m → Y → Prop}

theorem reaches (h : Complete p) (z : Bits m) : Reach (physical p.blank) (p.board z) := by
  obtain ⟨qs,path,_⟩ := h.all z
  exact ⟨qs,path⟩

theorem cube (h : Complete p) :
    Cube p.board (Filled (p.board (zeros m)) (p.board (ones m))) :=
  fullCube p.gates (fun z => closedPerm (h.reaches z))

theorem endpoints (h : Complete p) :
    Number (fun v => p.board (zeros m) v ≠ p.board (ones m) v) (3*m) ∧
    ∀ A, Filled (p.board (zeros m)) (p.board (ones m)) A →
      A p.blank = p.blank ∧ Within p.rule A (rescue p.side) ∧
      ∀ v, MD (emb (A v)) (emb v) ≤ 2 := by
  refine ⟨fullSlots p.gates,?_⟩
  intro A good
  obtain ⟨z,rfl⟩ := h.cube.onto A good
  obtain ⟨qs,ok,len⟩ := h.all z
  exact ⟨closedHole (h.reaches z),⟨qs,⟨p.blank,ok⟩,len⟩,h.small.2 z⟩

theorem standard (h : Complete p) (valid : p.Valid R) :
    Embed p.rule R p.base p.board := by
  constructor
  · intro z q x good
    obtain ⟨qs,ok,len⟩ := valid.make z q x good
    exact ⟨qs,⟨p.blank,ok⟩,len⟩
  intro z qs ok len
  exact valid.read z qs ((move_iff (closedHole (h.reaches z)) qs).mp ok) len

theorem threshold (h : Complete p) (valid : p.Valid R) (z : Bits m) (j : Nat) (hj : j ≤ m) :
    Within p.rule (p.board z) (p.base + 2*j) ↔ ∃ q x, R q x ∧ distance z q ≤ j := by
  have e := h.standard valid
  constructor
  · rintro ⟨qs,ok,len⟩
    obtain ⟨q,x,good,small⟩ := e.read z qs ok (by omega)
    exact ⟨q,x,good,by omega⟩
  rintro ⟨q,x,good,bound⟩
  obtain ⟨qs,ok,eq⟩ := e.make z q x good
  exact ⟨qs,ok,by omega⟩

#print axioms endpoints
#print axioms standard
#print axioms threshold
end Complete

end Grid
