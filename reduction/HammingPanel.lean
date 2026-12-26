-- SPDX-License-Identifier: MIT
import HammingPrograms

/-! 给上游装配的接口。本模块不声明任何未构造的编译器存在。
    只需给“费用位任意两个不同坐标能同时指定”的保护公式生成结果；
    同一公式的所有命令串必须共用一张开关表、目标和基费。 -/
namespace PuzzleLogic
open Physical SwitchCost Form
variable {s t a b m n : Nat} {Y Z : Type}

/-- 右下角行序目标。-/
def Corner (β : Pos n) := β.1.val+1=n ∧ β.2.val+1=n

structure Panel (s : Nat) where
  side : Nat
  blank : Pos side
  corner : Corner blank
  base : Nat
  board : Bits s → Board side
  gates : Gates board

namespace Panel
def rule (d : Panel s) := ordinary d.blank

def Valid (d : Panel s) (R : Bits s → Y → Prop) :=
  Embed (physical d.blank) R d.base d.board

abbrev Program (d : Panel s) (R : Bits s → Y → Prop) :=
  Engine (physical d.blank) R d.base d.board

def items (d : Panel (s+m)) (t : Bits m) := candidates d.board t
def closed (d : Panel (TripleSize s)) : Panel s :=
  ⟨d.side,d.blank,d.corner,d.base,fun z => d.board (padded z),d.gates.unpad⟩

theorem valid_closed (d : Panel (TripleSize s)) (f : Statement s (Fin a))
    (h : d.Valid (Holds (parityForm f))) :
    d.closed.Valid (Holds f) :=
  (Embed.change h (Change.same (fun q y => (parity_eval f q y).symm))).unpad

def program_closed (d : Panel (TripleSize s)) (f : Statement s (Fin a))
    (h : d.Program (Holds (parityForm f))) :
    d.closed.Program (Holds f) :=
  (h.change (Change.same (fun q y => (parity_eval f q y).symm))).unpad

theorem slots (d : Panel (s+m)) (t : Bits m) :
    Number (fun p => d.board (cat (zeros s) t) p ≠ d.board (cat (ones s) t) p) (3*s) :=
  d.gates.size t

end Panel

def Flexible (f : Statement s (Fin a)) : Prop :=
  Feasible (Holds f) ∧ ∀ i j : Fin s, ∀ v w, i≠j →
    ∃ q y, Holds f q y ∧ q i=v ∧ q j=w

theorem protect_ready (f : Statement s (Fin a)) (h : Feasible (Holds f)) :
    Flexible (parityForm f) := by
  constructor
  · obtain ⟨q,y,ok⟩ := h
    exact ⟨padded q,y,(parity_eval f _ _).mpr (by simpa [protectedRel] using ok)⟩
  intro i j v w ne
  obtain ⟨q,y,ok,p,t⟩ := protect_flexible h i j v w ne
  exact ⟨q,y,(parity_eval f _ _).mpr ok,p,t⟩

/-- 编译的语法输入与可行性证明分离。不给可行赋值也能取出生成的盘面和阈值。
    任何实际证明下游困难性的调用者仍须独立提供 run 和 certified。 -/
structure Builder where
  run : {s a : Nat} → Statement s (Fin a) → Panel s
  certified : ∀ {s a : Nat} (f : Statement s (Fin a)),
    Flexible f → (run f).Program (Holds f)

namespace Builder
variable (bld : Builder)

def output (f : Statement s (Fin a)) : Panel s := (bld.run (parityForm f)).closed

def program (f : Statement s (Fin a)) (h : Feasible (Holds f)) :
    (bld.output f).Program (Holds f) :=
  Panel.program_closed _ f (bld.certified _ (protect_ready f h))

def realize {R : Bits s → Y → Prop} {f : Statement s (Fin a)}
    (c : Change R (Holds f)) (h : Feasible R) : (bld.output f).Program R :=
  (bld.program f (c.feasible h)).change c

theorem distance (f : Statement s (Fin a)) (h : Feasible (Holds f))
    (z : Bits s) (j : Nat) :
    let d := bld.output f
    Exact d.rule (d.board z) (d.base+2*j) ↔ Nearest (Holds f) z j :=
  ((bld.program f h).embed.ordinary h).exact h z j

def singleProgram (f : Form (Fin a)) :
    (bld.output (singletonForm f)).Program (single (sat f)) :=
  bld.realize (Change.same (fun q y => (singleton_eval f q y).symm))
    ⟨one1,zeros a,Or.inl rfl⟩

/-- 给定解由显式 encode 产生。真距离为该给定解长或恰少二步。 -/
theorem singleDecision (f : Form (Fin a)) :
    let d := bld.output (singletonForm f)
    let w := (bld.singleProgram f).encode zero1 one1 (zeros a)
    d.rule.valid (d.board zero1) w ∧ w.length=d.base+2 ∧
    (Within d.rule (d.board zero1) d.base ↔ ∃ y, sat f y) ∧
    (Optimal d.rule (d.board zero1) w ↔ ¬∃ y, sat f y) ∧
    (Exact d.rule (d.board zero1) (w.length-2) ∨
      Exact d.rule (d.board zero1) w.length) := by
  let e := (bld.singleProgram f).ordinary ⟨one1,zeros a,Or.inl rfl⟩
  obtain ⟨ok,cost,opt⟩ := e.provided (zeros a)
  exact ⟨ok,cost,oneThreshold e.embed (zeros a),opt,
    (oneOptimal e.embed (zeros a) ok cost).2.2⟩

/-- 若所有最优解都带可验证的额外证书，则同一验证器经此构造也给不可满足性作证。 -/
theorem certificate (f : Form (Fin a))
    (proof : (d : Panel 1) → List (Pos d.side) → Y → Bool)
    (spec : ∀ (d : Panel 1) (w : List (Pos d.side)), d.rule.valid (d.board zero1) w →
      ((∃ y, proof d w y=true) ↔ Optimal d.rule (d.board zero1) w)) :
    let d := bld.output (singletonForm f)
    let w := (bld.singleProgram f).encode zero1 one1 (zeros a)
    (∃ y, proof d w y=true) ↔ ¬∃ y, sat f y := by
  have h := bld.singleDecision f
  exact (spec _ _ h.1).trans h.2.2.2.1

def twoFormula (f : Form (Fin a)) (g : Form (Fin b)) :=
  (chunk a b).renamed (pairForm f g)

theorem twoDecision (f : Form (Fin a)) (g : Form (Fin b)) :
    let d := bld.output (twoFormula f g)
    Exact d.rule (d.board zero2) (d.base+2) ↔ (∃ y, sat f y) ∧ ¬∃ z, sat g z := by
  let h : Feasible (double (sat f) (sat g)) :=
    ⟨one2,(zeros a,zeros b),Or.inl rfl,Or.inl rfl⟩
  have c := (pairChange f g).comp ((chunk a b).reindex (pairForm f g))
  exact twoDP ((bld.realize c h).embed.ordinary h) (zeros a,zeros b)

def safeProgram (f : Statement s (Fin a)) :
    (bld.output (guardForm f)).Program (safe (Holds f)) :=
  bld.realize (Change.same (fun q y => (guard_eval f q y).symm)) (safeFeasible _ (zeros a))

theorem worstDecision (f : Statement s (Fin a)) :
    let d := bld.output (guardForm f)
    let C := d.items zero1
    (WorstLE d.rule C d.base ↔ ∀ x, ∃ y, Holds f x y) ∧
    (¬WorstLE d.rule C d.base ↔ ∃ x, ∀ y, ¬Holds f x y) ∧
    (Worst d.rule C d.base ↔ ∀ x, ∃ y, Holds f x y) ∧
    (Worst d.rule C (d.base+2) ↔ ∃ x, ∀ y, ¬Holds f x y) ∧
    Number C (2^s) ∧ ∀ A, C A → Reach d.rule A ∧ A d.blank=d.blank :=
  boardSafe (bld.safeProgram f).embed (bld.output (guardForm f)).gates (zeros a)

theorem counting (f : Statement s (Fin a)) (k : Nat) :
    let d := bld.output (guardForm f)
    let C := d.items zero1
    (Number (fun p => C p ∧ Reach d.rule p ∧ Within d.rule p d.base) k ↔
      Number (fun x => ∃ y, Holds f x y) k) ∧
    (Number (fun p => C p ∧ Reach d.rule p ∧ ¬Within d.rule p d.base) k ↔
      Number (fun x => ¬∃ y, Holds f x y) k) :=
  boardCount (bld.safeProgram f).embed (bld.output (guardForm f)).gates (zeros a) k

theorem maxMin {H : Bits s → Bits a → Prop} {cost : Bits s → Bits a → Nat}
    {f : CostGraph s m (Fin a)} (g : Represents f H cost)
    (small : ∀ x y, H x y → cost x y≤m) (total : ∀ x, ∃ y, H x y)
    {v : Nat} (h : MaxMin H cost v) :
    let d := bld.output (matrixNet (Indexing.fin a) f)
    Worst d.rule (d.items (zeros m)) (d.base+2*v) := by
  have e := bld.realize (netChange (Indexing.fin a) g) (matrix_feasible _ _ total)
  exact boardMaxMin e.embed (bld.output (matrixNet (Indexing.fin a) f)).gates small total h

theorem dualDecision (F : Statement s (Fin a)) (G : Statement t (Fin b)) :
    let d := bld.output (dualNet (Indexing.fin a) (Indexing.fin b) F G)
    Worst d.rule (d.items (zeros 2)) (d.base+2) ↔ AllYes (runForm F) ∧ ¬AllYes (runForm G) := by
  let f := dualNet (Indexing.fin a) (Indexing.fin b) F G
  have g := matrix_feasible 2 (d2Cost (runForm F) (runForm G))
    (H:=free) (fun _ => ⟨(zeros a,zeros a,zeros b),trivial⟩)
  have e := bld.realize (dualNetChange (Indexing.fin a) (Indexing.fin b) F G) g
  exact boardD2 _ _ (zeros a,zeros b) e.embed (bld.output f).gates

theorem oracleSingle (p : Questions (Fin a) Empty n) (v : Nat) :
    let d := bld.output (npNet p)
    Exact d.rule (d.board (zeros (maxAnswer n))) v → readMin n d.base v=honest (npTree p) := by
  obtain ⟨x,h,_⟩ := (transcriptMin (npTree p) (zeros a)).1
  have g := priceFeasible (maxAnswer n) reversedRank (H:=positive (npTree p)) ⟨x,h⟩
  exact npRead p (bld.program (npNet p) ((npChange p).feasible g)).embed

theorem oracleWorst (p : Questions (Fin a) (Fin b) n) (v : Nat) :
    let d := bld.output (sigmaNet p)
    Worst d.rule (d.items (zeros (maxAnswer n))) v → readMax n d.base v=honest (sigmaTree p) := by
  have g := matrix_feasible (maxAnswer n) (reward (sigmaTree p)) (H:=free)
    (fun _ => ⟨fun _ => zeros b,trivial⟩)
  exact sigmaRead p (bld.program (sigmaNet p) ((sigmaChange p).feasible g)).embed
    (bld.output (sigmaNet p)).gates

def gameNet (turn : Bits s) (f : Form (Fin s)) :=
  Indexing.empty.renamed (guardForm (roleForm turn f))

theorem game (turn : Bits s) (f : Form (Fin s)) :
    let d := bld.output (gameNet turn f)
    alternating s (fun x y => Within d.rule (d.board (cmd (cat x y))) d.base) ↔
      quantified turn (sat f) := by
  let c := (gameChange turn f).comp (Indexing.empty.reindex _)
  have h := safeFeasible (gameBody turn (sat f)) ()
  exact strategy turn (sat f) ((bld.realize c h).embed.ordinary h)

end Builder

#print axioms Panel.valid_closed
#print axioms protect_ready
#print axioms Builder.distance
#print axioms Builder.singleDecision
#print axioms Builder.certificate
#print axioms Builder.twoDecision
#print axioms Builder.worstDecision
#print axioms Builder.counting
#print axioms Builder.maxMin
#print axioms Builder.dualDecision
#print axioms Builder.oracleSingle
#print axioms Builder.oracleWorst
#print axioms Builder.game
end PuzzleLogic
