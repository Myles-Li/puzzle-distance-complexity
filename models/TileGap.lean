-- SPDX-License-Identifier: MIT
-- 同一显式公式输出的逐点与总距离隔离，并给出任意大、确有更优解的见证族。
import TilePairing
namespace TileNet.Formula
open Physical PuzzleLogic TileCharge Separation

def Quadratic {n : Nat} (β : Pos n) (A : Board n) (w : List (Pos n)) :=
  ∀ u, (ordinary β).valid A u → u.length<w.length →
    (∃ k, Alignment β A w u k) ∧
    ∀ k, Alignment β A w u k → 9801*(n*n) ≤ 5000*k

variable {I : Type} [DecidableEq I] (q : Form I)

theorem summed :
    let r := (puzzle q).restore
    Quadratic r.blank r.board r.path := by
  obtain ⟨z,wrong,big⟩ := corner_distance q
  have w := (guarantee q).1
  dsimp only
  intro u good short
  refine ⟨alignment_exists ((move_iff w.blank _).mp w.solution)
    ((move_iff w.blank _).mp good),?_⟩
  intro k t
  have l := accumulated w wrong good short t
  unfold radius at l
  have sq := Nat.mul_le_mul big.1 big.1
  rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm 100] at sq
  exact Nat.le_trans sq (by omega)

theorem combined :
    let r := (puzzle q).restore
    r.Valid (∃ x, sat q x) ∧ Separated r.blank r.board r.path q.size ∧
      Quadratic r.blank r.board r.path ∧
      ((∃ u, (ordinary r.blank).valid r.board u ∧ u.length<r.path.length) ↔ ∃ x, sat q x) :=
  ⟨guarantee q,linear_isolation q,summed q,has_improvement q⟩

def chain : Nat → Form Nat
  | 0 => .lit true
  | t+1 => .op and (chain t) (.atom t)

theorem chain_ok (t : Nat) :
    (chain t).size=2*t+1 ∧ sat (chain t) (fun _ => true) := by
  unfold sat
  induction t with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih =>
    rw [chain,Form.size,Form.eval,ih.1,ih.2,Form.size,Form.eval]
    exact ⟨by omega,rfl⟩

theorem large_instances (t : Nat) :
    let q := chain t
    let r := (puzzle q).restore
    t<r.n ∧ r.Valid True ∧ Separated r.blank r.board r.path q.size ∧
      Quadratic r.blank r.board r.path ∧
      ∃ u, (ordinary r.blank).valid r.board u ∧ u.length<r.path.length := by
  obtain ⟨len,sat⟩ := chain_ok t
  obtain ⟨valid,l,b,short⟩ := combined (chain t)
  have ok := short.mpr ⟨_,sat⟩
  rw [eq_true (short.mp ok)] at valid
  refine ⟨?_,valid,l,b,ok⟩
  have h := gigantic (chain t)
  rw [len] at h
  have sq := Nat.mul_le_mul_left (2*t+1) (show 1≤2*t+1 by omega)
  rw [Nat.mul_one] at sq
  change t<(puzzle (chain t)).n
  omega

#print axioms summed
#print axioms combined
#print axioms large_instances
end TileNet.Formula


