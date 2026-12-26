-- SPDX-License-Identifier: MIT
-- 表必须逐格覆盖且遵守规定顺序。接受时可自动反推初盘是置换，避免缺行时按原位读值的歧义。
import TileReplay
namespace TileNet.Replay
open Physical TileCharge PuzzleLogic TileNet.Frame
variable {n : Nat}

def shape : Cells n → List (Pos n) → Answer
  | [],[] => (true,1)
  | [],_::_ | _::_,[] => (false,1)
  | (p,_)::t,q::s =>
    let z := shape t s
    (decide (p=q) && z.1,z.2+1)

theorem shape_ok (t : Cells n) (s : List (Pos n)) :
    ((shape t s).1=true ↔ t.map Prod.fst=s) ∧ (shape t s).2≤s.length+1 := by
  induction t generalizing s with
  | nil => cases s <;> simp [shape]
  | cons p t ih =>
    obtain ⟨i,j⟩ := p
    cases s with
    | nil => simp [shape]
    | cons q s =>
      obtain ⟨truth,count⟩ := ih s
      simp only [shape,Bool.and_eq_true,decide_eq_true_eq,truth,List.map_cons,List.cons.injEq,
        List.length_cons]
      exact ⟨trivial,by omega⟩

def check (r : Record) : Answer :=
  let full := shape r.cells (locations r.n)
  let home := decide (r.blank.1.val+1=r.n) && decide (r.blank.2.val+1=r.n)
  let result := run r.blank r.cells [] r.blank r.moves
  (full.1 && home && result.1,full.2+2+result.2)

def Good (r : Record) :=
  r.cells.map Prod.fst=locations r.n ∧ Corner r.blank ∧ Perm r.restore.board ∧
    r.restore.board r.blank = r.blank ∧ (ordinary r.blank).valid r.restore.board r.moves

theorem verified (r : Record) : (check r).1=true ↔ Good r := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,(shape_ok _ _).1,run_ok,table_nil]
  constructor
  · rintro ⟨⟨rows,corner⟩,path⟩
    have solved : Reach (physical r.blank) r.restore.board := ⟨_,path⟩
    exact ⟨rows,corner,closedPerm solved,closedHole solved,⟨_,path⟩⟩
  rintro ⟨rows,corner,_,hole,valid⟩
  exact ⟨⟨rows,corner⟩,(move_iff hole _).mp valid⟩

def bound (n k a : Nat) := n*n+3+(k+n*n+1)*(k+a+3)

theorem cost (r : Record) : (check r).2≤bound r.n r.moves.length r.cells.length := by
  have l := (shape_ok r.cells (locations r.n)).2
  rw [positions] at l
  have m := charge r.blank r.cells [] r.blank r.moves
  simp only [List.length_nil,Nat.add_zero] at m
  simp only [check,bound]
  omega

theorem complete (r : Instance) : r.save.cells.map Prod.fst=locations r.n := by
  simp only [Instance.save,Record.expand,List.map_map]
  exact List.map_id _

def limit (n : Nat) := n*n+3+(3*(n*n)+1)*(3*(n*n)+3)

theorem accepted {H : Prop} (r : Instance) (ok : r.Valid H) :
    (check r.save).1=true ∧ (check r.save).2≤limit r.n := by
  constructor
  · apply (verified _).mpr
    refine ⟨complete r,ok.1.corner,?_⟩
    have h : r.save.restore.Valid H := by rw [Instance.reload]; exact ok
    exact ⟨h.1.legal,h.1.blank,h.1.solution⟩
  refine Nat.le_trans (cost _) ?_
  have length := (Instance.save_len r ok).1
  have size := ok.1.size.2
  unfold bound limit
  rw [length]
  exact Nat.add_le_add_left (Nat.mul_le_mul (by change r.path.length+r.n*r.n+1≤_; omega)
    (by change r.path.length+r.n*r.n+3≤_; omega)) _

#print axioms verified
#print axioms cost
#print axioms accepted
end TileNet.Replay

namespace TileNet.Formula
open Physical PuzzleLogic TileNet.Frame
variable {I : Type} [DecidableEq I] (q : Form I)

theorem replay_full :
    let r := puzzle q
    (Replay.check r).1=true ∧ (Replay.check r).2≤Replay.limit r.n := by
  let r := Site.decision (draw q) (chip q).schedule
  exact Replay.accepted r (Site.decision_ok _ _)

#print axioms replay_full
end TileNet.Formula


