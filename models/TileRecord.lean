-- SPDX-License-Identifier: MIT
-- 显式有限交付。每个格号后紧跟当前标签，两者都是盘内坐标；不得将函数闭包当作已展开的盘。
import TileBoard
import HammingVerifier
namespace TileNet.Frame
open Physical PuzzleLogic

structure Record where
  n : Nat
  blank : Pos n
  cells : List (Pos n × Pos n)
  moves : List (Pos n)

namespace Record
variable {n : Nat}

def readAt (x : Pos n) : List (Pos n × Pos n) → Pos n
  | [] => x
  | (p,t)::r => if p=x then t else readAt x r

def expand (A : Board n) (ps : List (Pos n)) := ps.map (fun p => (p,A p))

theorem read_expand (A : Board n) (ps : List (Pos n)) (x : Pos n) (h : x ∈ ps) :
    readAt x (expand A ps)=A x := by
  induction ps with
  | nil => contradiction
  | cons y ys ih =>
    simp only [expand,List.map_cons,readAt]
    by_cases eq : y=x
    · rw [eq,if_pos rfl]
    rw [if_neg eq]
    exact ih ((List.mem_cons.mp h).resolve_left (Ne.symm eq))

def restore (r : Record) : Instance :=
  ⟨r.n,r.blank,fun x => readAt x r.cells,r.moves⟩

def pairs (r : Record) := 1+2*r.cells.length+r.moves.length
def replay (r : Record) := runCheck r.blank r.restore.board [] r.blank r.moves
def limit (n : Nat) := (3*(n*n)+1)*(2*(n*n)+3)

end Record

namespace Instance
variable (r : Instance) {H : Prop}

def save : Record := ⟨r.n,r.blank,Record.expand r.board (locations r.n),r.path⟩

theorem reload : r.save.restore = r := by
  have eq : (fun x => Record.readAt x r.save.cells) = r.board :=
    funext (fun x => Record.read_expand r.board _ x (in_locations x))
  change Instance.mk r.n r.blank _ r.path = r
  rw [eq]

theorem save_len (ok : r.Valid H) :
    r.save.cells.length=r.n*r.n ∧ r.save.pairs≤1+4*(r.n*r.n) := by
  have bound := ok.1.size.2
  have len : r.save.cells.length=r.n*r.n := by simp [save,Record.expand]
  refine ⟨len,?_⟩
  change 1+2*r.save.cells.length+r.path.length≤_
  rw [len]
  omega

-- charge 沿用 HammingVerifier 的内层交换栈计数，未把线性读表折入一次基本操作。
theorem replay_ok (ok : r.Valid H) :
    r.save.replay.1=true ∧ r.save.replay.2≤Record.limit r.n := by
  have board : r.save.restore.board = r.board :=
    funext (fun x => Record.read_expand r.board _ x (in_locations x))
  change (runCheck r.blank r.save.restore.board [] r.blank r.path).1=true ∧
    (runCheck r.blank r.save.restore.board [] r.blank r.path).2≤_
  rw [board]
  constructor
  · rw [runCheck_iff,table_nil]
    exact (move_iff ok.1.blank _).mp ok.1.solution
  have bound := ok.1.size.2
  apply Nat.le_trans (runCheck_charge _ _ _ _ _)
  unfold Record.limit
  exact Nat.mul_le_mul (by omega) (by simp; omega)

#print axioms reload
#print axioms save_len
#print axioms replay_ok
end Instance

namespace Site
open AIG DirectedTRVB
variable {I G : Type} [DecidableEq I] [DecidableEq G] {d : Circuit I G}
    {ii : Enum (Option I)} {gg : Enum (Option G)}
    (b : AIG.Frame.Blueprint (Guard.circuit d) ii gg none) (l : Layers d)

def deliver : Record := (decision b l).save

theorem delivered :
    let r := deliver b l
    r.n≤polynomial ii gg 0 ∧ r.restore.Valid (∃ x, eval l x=true) ∧
    r.cells.length=r.n*r.n ∧ r.pairs≤1+4*(r.n*r.n) ∧
    r.replay.1=true ∧ r.replay.2≤Record.limit r.n := by
  obtain ⟨bound,ok⟩ := direct b l
  obtain ⟨len,pairs⟩ := Instance.save_len _ ok
  refine ⟨bound,?_,len,pairs,Instance.replay_ok _ ok⟩
  change (decision b l).save.restore.Valid _
  rw [Instance.reload]
  exact ok

#print axioms delivered
end Site
end TileNet.Frame
