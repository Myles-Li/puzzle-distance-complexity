-- SPDX-License-Identifier: MIT
-- 并行 SAT 查询编译成单个标准盘。附带的合法解使用全否答复，不依赖真实的判定结果。
import TileOracle
namespace TileNet.Answers
open AIG DirectedTRVB SwitchCost Physical TileCharge PuzzleLogic TileNet.Frame
variable {m a : Nat} (q : Fin m → Form (Fin a)) (g : Form (Fin m))

def chip := Chip.compile (none : Input m a) (circuitForm q g)

instance gateEq : DecidableEq (chip q g).G := (chip q g).eqGate

def inputs (m a : Nat) :=
  FormulaCompile.option (FormulaCompile.sum (enumFin m) (FormulaCompile.prod (enumFin m) (enumFin a)))

def blueprint := AIG.Frame.blueprint (chip q g).net (inputs m a) (chip q g).gates none

theorem semantic (x : Input m a → Bool) : eval (chip q g).schedule x=true ↔ Accept q g x := by
  rw [chip,Chip.compile_eval]
  exact equiv q g x

theorem dimensions {k : Nat} (h : ∀ i,(q i).size≤k) :
    (inputs m a).seq.length=m+a*m+1 ∧
      (chip q g).gates.seq.length≤4*budget m k g.size := by
  constructor
  · simp only [inputs,FormulaCompile.option,FormulaCompile.sum,List.length_cons,
      List.length_append,List.length_map,FormulaCompile.prod_size,enumFin,indices_length]
  exact Nat.le_trans (Chip.compile_cost _ _).1 (Nat.mul_le_mul_left _ (formula_size q g h))

section
variable {G : Type} [DecidableEq G] {d : Circuit (Input m a) G}
    {ii : Enum (Input m a)} {gg : Enum G}
    (b : AIG.Frame.Blueprint d ii gg none) (l : Layers d)

def make : Instance :=
  ⟨Site.width b m,turn (Site.home b m),
    transform (Site.start b (select a) (separate m a) (ones m) (Nat.zero_le 1)),
    (Site.route b (select a) (separate m a) (ones m) (Nat.zero_le 1) l ready).map turn⟩

theorem make_ok (sem : ∀ x, eval l x=true ↔ Accept q g x) {y : Bits m} (hon : Honest q y) :
    let r := (make b l).save.restore
    (ordinary r.blank).valid r.board r.path ∧ r.path.length≤2*(r.n*r.n) ∧
      ∃ w, Tie.Cliques r.blank r.board w (sat g y) := by
  rw [Instance.reload]
  letI := b.q.eq
  let h := Site.verified b (select a) (separate m a) (ones m) (Nat.zero_le 1)
  have home := Site.at_corner b m
  have cap := (h.length_limit (side_pos (Site.blue b).2.1)).2
  obtain ⟨w,right⟩ := raw q g h l y sem hon home cap
  have ok := (sem _).mpr (startup q g)
  obtain ⟨walk,e,_⟩ := Site.route_ok b (select a) (separate m a) (ones m) (Nat.zero_le 1) l ready ok
  dsimp only [make]
  refine ⟨(move_iff right.flip.blank _).mpr (turn_solve walk),?_,_,right.flip.cliques⟩
  rw [List.length_map,e]
  exact Nat.le_trans (h.affordable l home ok) cap
end

def puzzle : Record := (make (blueprint q g) (chip q g).schedule).save

theorem assembled {y : Bits m} (hon : Honest q y) :
    let r := (puzzle q g).restore
    (ordinary r.blank).valid r.board r.path ∧ r.path.length≤2*(r.n*r.n) ∧
      ∃ w, Tie.Cliques r.blank r.board w (sat g y) :=
  make_ok q g (blueprint q g) (chip q g).schedule (semantic q g) hon

theorem decision {y : Bits m} (hon : Honest q y) :
    let r := (puzzle q g).restore
    (ordinary r.blank).valid r.board r.path ∧ Tie.Disconnected r.blank r.board ↔ sat g y := by
  obtain ⟨known,_,w,ok⟩ := assembled q g hon
  exact ⟨fun h => ok.disconnected.mp h.2,fun h => ⟨known,ok.disconnected.mpr h⟩⟩

theorem board_only {y : Bits m} (hon : Honest q y) :
    let r := (puzzle q g).restore
    Tie.Disconnected r.blank r.board ↔ sat g y := by
  obtain ⟨_,_,_,ok⟩ := assembled q g hon
  exact ok.disconnected

theorem recorded (r : Instance) (h : r.save.restore.path.length≤2*(r.save.restore.n*r.save.restore.n)) :
    r.save.cells.length=r.save.n*r.save.n ∧ r.save.pairs≤1+4*(r.save.n*r.save.n) := by
  rw [Instance.reload] at h
  have len : r.save.cells.length=r.n*r.n := by
    simp only [Instance.save,Record.expand,List.length_map,positions]
  refine ⟨len,?_⟩
  change 1+2*r.save.cells.length+r.path.length≤1+4*(r.n*r.n)
  omega

theorem size :
    let v := puzzle q g
    v.n≤Site.quartic (inputs m a) (chip q g).gates m ∧
      v.cells.length=v.n*v.n ∧ v.pairs≤1+4*(v.n*v.n) := by
  obtain ⟨ties,cols⟩ := AIG.Frame.exact_plan (chip q g).net (inputs m a) (chip q g).gates none
  have bound := Site.compact (blueprint q g) (Site.by_counts _ ties cols) m
  obtain ⟨y,hon⟩ := truth q
  have len := (assembled q g hon).2.1
  exact ⟨bound,recorded (make (blueprint q g) (chip q g).schedule) len⟩

#print axioms puzzle
#print axioms dimensions
#print axioms assembled
#print axioms board_only
#print axioms size
end TileNet.Answers


