-- SPDX-License-Identifier: MIT
-- 真实滑块和普通 Loopover 的尺寸阈值。把抽象编译器特化到两题。
import PuzzleSizes
import AdapClock
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
namespace SizeGate
open Threshold Mode

def growthPoly (a t : Nat) : Poly := .prod (.lit (2^t)) (.power .arg a)
theorem growth_cap {D : Nat → Nat} {a t : Nat} (h : Upper D a t) :
    Cap D (growthPoly a t) := by
  intro n hn
  simpa [growthPoly,Poly.eval] using h n hn

def slidePoly := growthPoly 3 64
def loopPoly := growthPoly 2 11
theorem slide_cap : Cap slider slidePoly := growth_cap slider_growth.2
theorem loop_cap : Cap loopover loopPoly := growth_cap loopover_growth.2

-- 正负一个文字分别覆盖普通多对一和取补的情形。
def one (f : Circuit → Tape) (pos : Bool) : Ask := fun C => [⟨pos,f C⟩]
def OneReduction (D : Nat → Nat) (f : Circuit → Tape) (pos : Bool) :=
  ∀ C, SAT C ↔ if pos then Gate (threshold D) unary (f C) else ¬Gate (threshold D) unary (f C)
theorem one_ok {D : Nat → Nat} {f : Circuit → Tape} {pos : Bool}
    (h : OneReduction D f pos) : Reduces (threshold D) unary (one f pos) := by
  intro C
  simp [one,TrueLit,h C]
theorem one_size {f : Circuit → Tape} {p : Poly} (pos : Bool)
    (h : ∀ B, (f B).length≤p.eval (size B)) : Bounded (.sum p (.lit 1)) (one f pos) := by
  intro B
  simp [one,Poly.eval]
  have := h B
  omega

theorem one_search {D : Nat → Nat} {f : Circuit → Tape} {pos : Bool} {p : Poly}
    (h : OneReduction D f pos) (lim : ∀ B, (f B).length≤p.eval (size B)) :
    let r := Poly.sum p (.lit 1)
    ∀ C, Correct C (uniAlgorithm (one f pos) r C).1 ∧
      (uniAlgorithm (one f pos) r C).2≤(fullClock r).eval (size C) :=
  poly_search (one_ok h) (threshold_up _) (one_size pos lim)

-- 任何带符号析取归约。结论同时给实际见证和显式多项式记录开销。
theorem either_unary {F : Ask} {p : Poly}
    (red : Reduces (threshold slider) unary F ∨ Reduces (threshold loopover) unary F)
    (h : Bounded p F) :
    ∀ C, Correct C (uniAlgorithm F p C).1 ∧
      (uniAlgorithm F p C).2≤(fullClock p).eval (size C) := by
  rcases red with a|b
  · exact poly_search a (threshold_up _) h
  exact poly_search b (threshold_up _) h

-- 常数个不同尺寸，仅约束真实路径。两种棋盘的上界多项式不同。
theorem slide_adaptive {G : Adaptive.Generator} {q t : Poly} {c : Nat}
    (h : Adaptive.Reduction slider G q t c) (C : Circuit) :
    Correct C (Adaptive.timed G slidePoly q t c C).1 ∧
    (Adaptive.timed G slidePoly q t c C).2≤(Adaptive.boundPoly slidePoly q t c).eval (size C) :=
  Adaptive.poly_search slide_cap h C

theorem loop_adaptive {G : Adaptive.Generator} {q t : Poly} {c : Nat}
    (h : Adaptive.Reduction loopover G q t c) (C : Circuit) :
    Correct C (Adaptive.timed G loopPoly q t c C).1 ∧
    (Adaptive.timed G loopPoly q t c C).2≤(Adaptive.boundPoly loopPoly q t c).eval (size C) :=
  Adaptive.poly_search loop_cap h C

-- 双二进制线性长度假设的有限量化。A 及 b 对根电路固定，对所有残余电路统一。
theorem slide_binary {C : Circuit} {F : Ask} {L H A b : Nat}
    (h : Reduces (threshold slider) binary F) (bound : lengthBound C F L)
    (row : RowsBound C F H) (step : variableBound C F A b 1) :
    let solver := variableAlgorithm C F L A b 1 3 9
    Correct C solver.1 ∧ solver.2 ≤
      traceBound C.vars H (A*C.vars+b+9+3+1) (2^((A*C.vars+(b+16))/(A+4))) :=
  binary_clock h slider_growth.1 bound row step

theorem loop_binary {C : Circuit} {F : Ask} {L H A b : Nat}
    (h : Reduces (threshold loopover) binary F) (bound : lengthBound C F L)
    (row : RowsBound C F H) (step : variableBound C F A b 1) :
    let solver := variableAlgorithm C F L A b 1 2 1
    Correct C solver.1 ∧ solver.2 ≤
      traceBound C.vars H (A*C.vars+b+1+2+1) (2^((A*C.vars+(b+6))/(A+3))) :=
  binary_clock h loopover_growth.1 bound row step

end SizeGate
#print axioms SizeGate.slide_cap
#print axioms SizeGate.loop_cap
#print axioms SizeGate.one_search
#print axioms SizeGate.either_unary
#print axioms SizeGate.slide_adaptive
#print axioms SizeGate.loop_adaptive
#print axioms SizeGate.slide_binary
#print axioms SizeGate.loop_binary
