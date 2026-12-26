-- SPDX-License-Identifier: MIT
-- 额外核查。实际记录每次调用归约所接收的电路，再分别计算内部工作量与归约费用。
import PuzzleTransfer
import GateWordAligned

set_option maxHeartbeats 1500000
set_option maxRecDepth 5500
namespace TransferAudit
open SizeGate SizeGate.Mode Threshold

abbrev MapSAT := Circuit → Tape

-- 对每个子问题恰调用一次 f。仅为核算而保留原始参数，相同电路多次出现仍逐次计费。
def askBatch (C : Circuit) (f : MapSAT) (L : Nat) :
    List Bits → List (Row Bits) × List Circuit
  | [] => ([], [])
  | x :: xs =>
    let B := restrict C x
    let word := f B
    let arg := SizeGate.compile unary L 0 0 ⟨true, word⟩
    let tail := askBatch C f L xs
    (⟨x, arg.1, arg.2⟩ :: tail.1, B :: tail.2)

theorem batch_spec (C : Circuit) (f : MapSAT) (L j : Nat) (xs : List Bits) :
    (askBatch C f L xs).1 = queries (lines C (direct f) unary L 0 0 j) xs ∧
    (askBatch C f L xs).2 = xs.map (restrict C) := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs h =>
    simp only [askBatch, queries, lines, direct, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, h.2]
    have e := h.1
    unfold lines direct at e
    rw [e]
    exact ⟨rfl,True.intro⟩

-- 各层只计算一次，返回保留的候选、原来的记录数和完整调用表。
def layers (C : Circuit) (f : MapSAT) (L : Nat) :
    Nat → (List Bits × Nat) × List Circuit
  | 0 => (([[]],1),[])
  | j+1 =>
    let prev := layers C f L j
    let next := expand (child false j) (child true j) prev.1.1
    let batch := askBatch C f L next
    let pick := timedBucket (unaryBits L (j+1)) 0 batch.1
    let keep := if next.length ≤ pick.1.length then next else pick.1
    ((keep,prev.1.2+1+prev.1.1.length+2*next.length+batch.1.length+pick.2),
      prev.2 ++ batch.2)

theorem layers_spec (C : Circuit) (f : MapSAT) (L j : Nat) :
    (layers C f L j).1 = timedLayers C (direct f) unary L 0 0 (unaryBits L) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [layers, timedLayers, ih, (batch_spec C f L (j+1) _).1]

theorem calls_spec (C : Circuit) (f : MapSAT) (L : Nat)
    (width : ∀ j, j≤C.vars → (unaryLayer C (direct f) L j).length ≤ 4*L+2)
    (j : Nat) (hj : j≤C.vars) :
    (layers C f L j).2.length ≤ j*(8*L+4) ∧
    ∀ B ∈ (layers C f L j).2, size B ≤ size C := by
  induction j with
  | zero => simp [layers]
  | succ j ih =>
    have h := Nat.le_of_succ_le hj
    obtain ⟨a,b⟩ := ih h
    let prev := layers C f L j
    let next := expand (child false j) (child true j) prev.1.1
    have w : prev.1.1.length ≤ 4*L+2 := by
      dsimp only [prev]
      rw [layers_spec, layers_eq]
      exact width j h
    have eq : (layers C f L (j+1)).2 = prev.2 ++ next.map (restrict C) := by
      change prev.2 ++ (askBatch C f L next).2 = _
      rw [(batch_spec C f L (j+1) next).2]
    rw [eq]
    constructor
    · have t : next.length=2*prev.1.1.length := branch_len j _
      rw [List.length_append,List.length_map,Nat.succ_mul]
      change prev.2.length ≤ _ at a
      omega
    refine (@Threshold.all_cat Circuit (fun B => size B ≤ size C) prev.2
      (next.map (restrict C))).mpr ⟨b,?_⟩
    intro B hb
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hb
    exact size_restrict C x

def run (C : Circuit) (f : MapSAT) (L : Nat) : (Option Bits × Nat) × List Circuit :=
  let last := layers C f L C.vars
  ((takeWitness C last.1.1,last.1.2+last.1.1.length),last.2)

theorem run_spec (C : Circuit) (f : MapSAT) (L : Nat) :
    (run C f L).1 = timedSolve C (direct f) unary L 0 0 (unaryBits L) := by
  simp only [run, timedSolve, layers_spec]

-- 每个电路的费用可不同。这里只要求它不超过同一个非负系数多项式。
def bill (price : Circuit → Nat) : List Circuit → Nat
  | [] => 0
  | x::xs => price x + bill price xs

theorem bill_le (C : Circuit) (price : Circuit → Nat) (t : Poly)
    (rate : ∀ B, price B ≤ t.eval (size B))
    (xs : List Circuit) (small : ∀ B ∈ xs, size B ≤ size C) :
    bill price xs ≤ xs.length*t.eval (size C) := by
  induction xs with
  | nil => simp [bill]
  | cons x xs ih =>
    have a := Nat.le_trans (rate x) (t.inc (small x (by simp)))
    have b := ih (fun B h => small B (by simp [h]))
    rw [bill,List.length_cons,Nat.succ_mul]
    omega

-- 单次归约恰产生一条查询，故把一般析取情形的行数参数收紧为 1。
def chargedBound (v L T : Nat) : Nat :=
  traceBound v 1 (2*L+2) (4*L+2) + v*(8*L+4)*T + 71

theorem quadratic (v L : Nat) :
    chargedBound v L L = v*(72*(L*L)+136*L+52)+4*L+74 := by
  have mid : quota 1 (2*L+2) (4*L+2) + (8*L+4)*L =
      72*(L*L)+136*L+52 := by
    unfold quota
    rw [Nat.one_mul, show 4*(2*L+2)+2 = 8*L+10 by omega,
      show 2*(4*L+2) = 8*L+4 by omega]
    rw [Nat.add_mul (8*L) 10, Nat.mul_add (8*L), Nat.add_mul (8*L) 4]
    rw [show 8*L*(8*L)=64*(L*L) by
      rw [Nat.mul_assoc 8 L (8*L),Nat.mul_left_comm L 8 L,← Nat.mul_assoc],
      Nat.mul_assoc 8 L L, Nat.mul_comm (8*L) 4]
    omega
  unfold chargedBound traceBound
  rw [←mid,Nat.mul_add v _ ((8*L+4)*L), Nat.mul_assoc v (8*L+4) L]
  omega

def solve (f : MapSAT) (p : Poly) (C : Circuit) :=
  run C f (p.eval (size C))

theorem search_bill {D : Nat → Nat} {f : MapSAT} {p t : Poly} {price : Circuit → Nat}
    (red : Karp (threshold D) unary f)
    (lengthLimit : ∀ B, (f B).length ≤ p.eval (size B))
    (rate : ∀ B, price B ≤ t.eval (size B)) (C : Circuit) :
    let s := solve f p C
    Correct C s.1.1 ∧ s.2.length ≤ C.vars*(8*p.eval (size C)+4) ∧
    (∀ B ∈ s.2, size B ≤ size C) ∧
    s.1.2 + bill price s.2 + 71 ≤ chargedBound C.vars (p.eval (size C)) (t.eval (size C)) := by
  let m := size C
  let L := p.eval m
  have lim : ∀ B, size B ≤ size C → (f B).length ≤ L :=
    fun B h => Nat.le_trans (lengthLimit B) (p.inc h)
  obtain ⟨valid,fw⟩ := unary_karp C red lim
  obtain ⟨count,small⟩ := calls_spec C f L fw C.vars (Nat.le_refl _)
  have nrow : RowsBound C (direct f) 1 := by
    intro B _
    exact Nat.le_refl _
  have depth : ∀ j, j≤C.vars → unaryBits L j ≤ 2*L+2 :=
    fun _ _ => width_small (2*L+1)
  have cost : (timedSolve C (direct f) unary L 0 0 (unaryBits L)).2 ≤
      traceBound C.vars 1 (2*L+2) (4*L+2) :=
    trace_cost nrow depth fw
  have b : bill price (layers C f L C.vars).2 ≤ C.vars*(8*L+4)*t.eval m :=
    Nat.le_trans (bill_le C price t rate _ small) (Nat.mul_le_mul_right _ count)
  dsimp only [solve]
  rw [run_spec, timed_solve_eq]
  exact ⟨valid,count,small,Nat.add_le_add_right (Nat.add_le_add cost b) 71⟩

open SizeGate.Word

-- 一对同时适用于两种游戏的固定合法输入。步数上限故意用宽松的既有界。
-- 不需要知道任何一个上帝之数的精确值。
def encodeAnswer (b : Bool) : Tape :=
  encode unary 2 (if b then 2^67 else 0)

theorem bounded_code (b : Bool) : (encodeAnswer b).length ≤ 71 := by
  rw [encodeAnswer, unary_len]
  have h : width (if b then 2^67 else 0) ≤ 68 :=
    width_le (by cases b <;> decide) (by decide)
  omega

theorem side_two (d : Kind) : 0 < radius d 2 ∧ radius d 2 ≤ 2^67 := by
  cases d with
  | slide =>
    obtain ⟨_,lo,hi⟩ := slider_spec 2 (by decide)
    change 0 < slider 2 ∧ slider 2 ≤ 2^67
    constructor
    · change 8 ≤ 512 * slider 2 at lo
      omega
    · exact Nat.le_trans hi (by decide)
  | loop =>
    obtain ⟨_,lo,hi⟩ := loopover_spec 2 (by decide)
    change 0 < loopover 2 ∧ loopover 2 ≤ 2^67
    constructor
    · change 4 ≤ 2 * loopover 2 at lo
      omega
    · exact Nat.le_trans hi (by decide)

theorem encode_iff (d : Kind) (b : Bool) :
    Gate (threshold (radius d)) unary (encodeAnswer b) ↔ b=true := by
  obtain ⟨lo,hi⟩ := side_two d
  unfold encodeAnswer Gate
  rw [parse_code unary 2 _ (Nat.le_refl _)]
  change radius d 2 ≤ (if b then 2^67 else 0) ↔ b=true
  cases b
  · simp [Nat.not_le_of_gt lo]
  · simp [hi]

-- 这里 Decision 只谈逻辑正确性。算法的时间界单独陈述。
def Decision (g : Circuit → Bool) := ∀ C, SAT C ↔ g C=true
def emit (g : Circuit → Bool) (C : Circuit) := encodeAnswer (g C)

theorem reverse_iff (d : Kind) (g : Circuit → Bool) :
    Decision g ↔ Karp (threshold (radius d)) unary (emit g) := by
  constructor
  · intro ok C
    exact (ok C).trans (encode_iff d (g C)).symm
  intro red C
  exact (red C).trans (encode_iff d (g C))

def answer (f : MapSAT) (p : Poly) (C : Circuit) : Bool :=
  match (solve f p C).1.1 with
  | some _ => true
  | none => false

theorem answer_iff {f : MapSAT} {p : Poly} {C : Circuit}
    (ok : Correct C (solve f p C).1.1) : SAT C ↔ answer f p C=true := by
  rw [ok.1]
  unfold answer
  cases (solve f p C).1.1 <;> simp

-- 出发点可以是任何固定阈值族。输出的同一程序同时适用于两种实际游戏。
-- 这里核对归约过程的算术和逻辑。源语言完全性与常规位模型的模拟见正文。
theorem transfer {D : Nat → Nat} {f : MapSAT} {p t : Poly} {price : Circuit → Nat}
    (red : Karp (threshold D) unary f)
    (lengthLimit : ∀ B, (f B).length ≤ p.eval (size B))
    (rate : ∀ B, price B ≤ t.eval (size B)) :
    Decision (answer f p) ∧
    (∀ d : Kind, Karp (threshold (radius d)) unary (emit (answer f p))) ∧
    ∀ C, let s := solve f p C
         Correct C s.1.1 ∧ s.2.length ≤ C.vars*(8*p.eval (size C)+4) ∧
         (∀ B ∈ s.2, size B ≤ size C) ∧
         s.1.2 + bill price s.2 + (emit (answer f p) C).length ≤
           chargedBound C.vars (p.eval (size C)) (t.eval (size C)) := by
  have correct : Decision (answer f p) := fun C =>
    answer_iff (search_bill red lengthLimit rate C).1
  refine ⟨correct,fun d => (reverse_iff d _).mp correct,?_⟩
  intro C
  obtain ⟨ok,a,b,paid⟩ := search_bill red lengthLimit rate C
  exact ⟨ok,a,b,Nat.le_trans (Nat.add_le_add_left (bounded_code _) _) paid⟩

-- 令输出长度受归约运行时间限制即可合并两条数值假设。
theorem from_game {d : Kind} {f : MapSAT} {p : Poly} {price : Circuit → Nat}
    (red : Karp (threshold (radius d)) unary f)
    (paid : ∀ B, (f B).length ≤ price B ∧ price B ≤ p.eval (size B)) :
    Decision (answer f p) ∧
    (∀ e : Kind, Karp (threshold (radius e)) unary (emit (answer f p))) ∧
    ∀ C, let s := solve f p C
         Correct C s.1.1 ∧ s.2.length ≤ C.vars*(8*p.eval (size C)+4) ∧
         (∀ B ∈ s.2, size B ≤ size C) ∧
         s.1.2 + bill price s.2 + (emit (answer f p) C).length ≤
           C.vars*(72*(p.eval (size C)*p.eval (size C))+136*p.eval (size C)+52) +
           4*p.eval (size C)+74 :=
  by
    simpa only [quadratic] using
      (transfer red (fun B => Nat.le_trans (paid B).1 (paid B).2) (fun B => (paid B).2))

-- 对照实验。所有规模下都能产生很短的正确输出，却可能用遍全部赋值。
-- 同时返回检查过的叶子数，因此两支都计入费用，不能把求值成本忽略掉。
def exhaustive : Nat → (Bits → Bool) → Bool × Nat
  | 0, test0 => (test0 [], 1)
  | k+1, test0 =>
    let a := exhaustive k (fun y => test0 (false::y))
    let b := exhaustive k (fun y => test0 (true::y))
    (a.1 || b.1, a.2+b.2)

theorem exhaustive_spec (k : Nat) (test0 : Bits → Bool) :
    ((∃ x : Bits, x.length=k ∧ test0 x=true) ↔ (exhaustive k test0).1=true) ∧
    (exhaustive k test0).2 = 2^k := by
  induction k generalizing test0 with
  | zero =>
    refine ⟨⟨?_,fun e => ⟨[],rfl,e⟩⟩,rfl⟩
    rintro ⟨x,h,e⟩
    cases x with
    | nil => exact e
    | cons _ _ => contradiction
  | succ k ih =>
    obtain ⟨a,u⟩ := ih (fun y => test0 (false::y))
    obtain ⟨b,v⟩ := ih (fun y => test0 (true::y))
    simp only [exhaustive, Bool.or_eq_true, ←a, ←b, u,v, Nat.pow_succ, Nat.mul_two]
    refine ⟨⟨?_,?_⟩,True.intro⟩
    · rintro ⟨x,h,e⟩
      cases x with
      | nil => contradiction
      | cons head tail =>
        have len : tail.length=k := Nat.succ.inj h
        cases head
        · exact Or.inl ⟨tail,len,e⟩
        · exact Or.inr ⟨tail,len,e⟩
    rintro (⟨x,h,e⟩|⟨x,h,e⟩)
    · exact ⟨false::x,by simp [h],e⟩
    exact ⟨true::x,by simp [h],e⟩

def slow (C : Circuit) := exhaustive C.vars (test C)

theorem short_output :
    (∀ d : Kind, Karp (threshold (radius d)) unary (emit (fun C => (slow C).1))) ∧
    ∀ C, (emit (fun B => (slow B).1) C).length ≤ 71 ∧ (slow C).2 = 2^C.vars := by
  constructor
  · intro d
    apply (reverse_iff d _).mp
    exact fun C => (exhaustive_spec C.vars (test C)).1
  exact fun C => ⟨bounded_code _, (exhaustive_spec C.vars (test C)).2⟩

-- 两个电路仅用于运行检查。上面的定理对任意规模的电路成立。
def sampleYes : Circuit := ⟨2,[.inp 0, .inp 1, .nand 0 1]⟩
def sampleNo : Circuit := ⟨2,[.lit false]⟩
def demo (C : Circuit) := solve (emit (fun B => (slow B).1)) (.lit 71) C
#guard (demo sampleYes).1.1.isSome
#guard (demo sampleNo).1.1.isNone
#guard (demo sampleYes).2.length == 4
#guard (demo sampleNo).2.length == 4

end TransferAudit
#print axioms TransferAudit.batch_spec
#print axioms TransferAudit.layers_spec
#print axioms TransferAudit.calls_spec
#print axioms TransferAudit.run_spec
#print axioms TransferAudit.bill_le
#print axioms TransferAudit.quadratic
#print axioms TransferAudit.search_bill
#print axioms TransferAudit.bounded_code
#print axioms TransferAudit.side_two
#print axioms TransferAudit.encode_iff
#print axioms TransferAudit.reverse_iff
#print axioms TransferAudit.answer_iff
#print axioms TransferAudit.transfer
#print axioms TransferAudit.from_game
#print axioms TransferAudit.exhaustive_spec
#print axioms TransferAudit.short_output

