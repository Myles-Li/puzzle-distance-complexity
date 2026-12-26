-- SPDX-License-Identifier: MIT
import GridEngine

/-!
先给定若干自由三元组，再把其余三元组按轮分给短解方和对手。
每轮双方各一次选择。计数对象是能令短解方获胜的前缀，不数策略、整局或滑步见证。
-/
namespace Grid.Round
open TileCharge Physical SwitchCost PuzzleLogic
variable {m s : Nat}

/-- t 指明原公式的各个量词。自由变量沿用低编号，量化变量取本轮有效行动的编号。 -/
def pin (m : Nat) (t : Bits s) : Sum (Fin m) (Fin s) → Sum (Fin (m+(s+s))) (Fin 0)
  | .inl i => .inl (leftIdx (s+s) i)
  | .inr i => .inl (rightIdx m (if t i then leftIdx s i else rightIdx s i))

def matrix (t : Bits s) (f : Statement m (Fin s)) : Statement (m+(s+s)) (Fin 0) :=
  f.rename (pin m t)

theorem size (t : Bits s) (f : Statement m (Fin s)) :
    (guardForm (matrix t f)).size=f.size+2 := by
  rw [guard_size,matrix,Form.rename_size]

theorem value (t : Bits s) (f : Statement m (Fin s)) (x : Bits m)
    (a b : Bits s) (u : Bits 0) :
    Holds (matrix t f) (cat x (cat a b)) u ↔ Holds f x (mergeRoles t a b) := by
  have e : (fun i => labels (cat x (cat a b)) u (pin m t i)) =
      labels x (mergeRoles t a b) := by
    funext i
    cases i with
    | inl i => simp [pin]
    | inr i => cases h : t i <;> simp [pin,mergeRoles,h]
  rw [Holds,matrix,Form.rename_eval,e,Holds]

def build (t : Bits s) (f : Statement m (Fin s)) : Panel ((m+(s+s))+1) :=
  Grid.compile (guardForm (matrix t f))

def play (p : Panel ((m+(s+s))+1)) (x : Bits m) (a b : Bits s) :=
  p.board (cmd (cat x (cat a b)))

def wins (p : Panel ((m+(s+s))+1)) (x : Bits m) :=
  alternating s (fun a b => Within p.rule (play p x a b) p.base)

/-- 两个档位的充要条件同时成立，任何一局的最终盘均可达。 -/
theorem leaf (t : Bits s) (f : Statement m (Fin s)) (x : Bits m) (a b : Bits s) :
    let p := build t f
    let A := play p x a b
    let test := Holds f x (mergeRoles t a b)
    (Within p.rule A p.base ↔ test) ∧
    (Exact p.rule A p.base ↔ test) ∧
    (Exact p.rule A (p.base+2) ↔ ¬test) := by
  let g := matrix t f
  have e := Embed.change (Grid.engine (guardForm g)).embed
    (Change.same (fun q y => (guard_eval g q y).symm))
  have o := e.ordinary (safeFeasible _ (zeros 0))
  have yes : (∃ u, Holds g (cat x (cat a b)) u) ↔ Holds f x (mergeRoles t a b) := by
    constructor
    · rintro ⟨u,ok⟩
      exact (value t f x a b u).mp ok
    intro ok
    exact ⟨zeros 0,(value t f x a b _).mpr ok⟩
  have h := safeThreshold o (zeros 0) (cat x (cat a b))
  have pair := safeExact o (zeros 0) (cat x (cat a b))
  exact ⟨h.trans yes,pair.1.trans yes,pair.2.trans (not_congr yes)⟩

theorem winning (t : Bits s) (f : Statement m (Fin s)) (x : Bits m) :
    wins (build t f) x ↔ quantified t (Holds f x) := by
  rw [wins,←addDummy t (Holds f x)]
  exact alternating_congr _ _ (fun a b => (leaf t f x a b).1)

theorem count (t : Bits s) (f : Statement m (Fin s)) (k : Nat) :
    Number (wins (build t f)) k ↔ Number (fun x => quantified t (Holds f x)) k := by
  have e : wins (build t f)=(fun x => quantified t (Holds f x)) :=
    funext fun x => propext (winning t f x)
  rw [e]

#print axioms size
#print axioms value
#print axioms leaf
#print axioms winning
#print axioms count


/-- 前缀和每轮各占一个开关。最后一个费用开关始终固定为零。 -/
def cell {n : Nat} (p : Panel (n+1)) (i : Fin n) (u : Option Bool) :=
  p.gates.slot (leftIdx 1 i) u

theorem independent {n : Nat} (p : Panel (n+1)) (i j : Fin n) (u v : Option Bool)
    (e : cell p i u=cell p j v) : i=j ∧ u=v := by
  obtain ⟨id,uv⟩ := p.gates.slot_one _ _ _ _ e
  have val := congrArg (fun z : Fin (n+1) => z.val) id
  exact ⟨Fin.ext val,uv⟩

theorem read {n : Nat} (p : Panel (n+1)) (x : Bits n) (i : Fin n) (u : Option Bool) :
    p.board (cmd x) (cell p i u)=
    p.board (cmd (if x i then ones n else zeros n)) (cell p i u) := by
  rw [cell,p.gates.mode]
  cases a : x i <;> simp [cmd,a,ones,zeros]

theorem different {n : Nat} (p : Panel (n+1)) (w : Pos p.side) :
    p.board (cmd (zeros n)) w ≠ p.board (cmd (ones n)) w ↔
      ∃ i u, w=cell p i u :=
  p.gates.moved_free zero1 w

theorem setup (t : Bits s) (f : Statement m (Fin s)) :
    let p := build t f
    p.side ≤ degreeFive (m+(s+s)+1) 0 (f.size+2) ∧ Complete p ∧
    Cube (fun y : Bits (m+(s+s)) => p.board (cmd y)) (p.items zero1) ∧
    Number (p.items zero1) (2^(m+(s+s))) ∧
    Number (fun w => p.board (cmd (zeros (m+(s+s)))) w ≠
      p.board (cmd (ones (m+(s+s)))) w) (3*(m+(s+s))) := by
  obtain ⟨limit,h,v⟩ := Grid.compile_ok (guardForm (matrix t f))
  rw [size] at limit
  have yes : Feasible (Holds (guardForm (matrix t f))) := by
    obtain ⟨z,u,ok⟩ := safeFeasible (Holds (matrix t f)) (zeros 0)
    exact ⟨z,u,(guard_eval _ z u).mpr ok⟩
  have bij := physicalCube v yes (build t f).gates zero1
  exact ⟨limit,h,bij,bij.countAll,(build t f).slots zero1⟩

#print axioms independent
#print axioms read
#print axioms different
#print axioms setup

end Grid.Round
