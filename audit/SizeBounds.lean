-- SPDX-License-Identifier: MIT
-- 对数建议以外的统一算法界。上界是实程序的记录量，归约器本身的时间另计。
import SizeClock
set_option maxHeartbeats 750000
set_option maxRecDepth 4096
namespace SizeGate
open Mode Threshold
variable {C : Circuit} {P : Pred} {D : Nat → Nat} {F : Ask} {a s L H A b B r : Nat}

-- 任意非负整系数的加、乘多项式。形参是电路长度。
inductive Poly where
  | arg
  | lit (k : Nat)
  | sum (p q : Poly)
  | prod (p q : Poly)

def Poly.eval (m : Nat) : Poly → Nat
  | .arg => m
  | .lit k => k
  | .sum p q => p.eval m+q.eval m
  | .prod p q => p.eval m*q.eval m
theorem Poly.inc (p : Poly) {m n : Nat} (h : m≤n) : p.eval m≤p.eval n := by
  induction p with
  | arg => exact h
  | lit _ => exact Nat.le_refl _
  | sum _ _ ia ib => exact Nat.add_le_add ia ib
  | prod _ _ ia ib => exact Nat.mul_le_mul ia ib

def Bounded (p : Poly) (F : Ask) :=
  ∀ B, (F B).length≤p.eval (size B) ∧
    ∀ z∈F B, z.word.length≤p.eval (size B)
theorem Bounded.lim {p : Poly} (h : Bounded p F) (C : Circuit) :
    RowsBound C F (p.eval (size C)) ∧ lengthBound C F (p.eval (size C)) :=
  ⟨fun B hb => Nat.le_trans (h B).1 (p.inc hb),
   fun B hb z hz => Nat.le_trans ((h B).2 z hz) (p.inc hb)⟩

def fullClock (p : Poly) : Poly :=
  let d := Poly.sum (.prod (.lit 2) p) (.lit 2)
  let w := Poly.sum (.prod (.lit 4) p) (.lit 2)
  let c := Poly.sum (.sum (.lit 2) (.prod (.lit 5) w))
    (.prod (.sum (.prod (.lit 4) d) (.lit 2)) (.prod p (.prod (.lit 2) w)))
  .sum (.sum (.lit 1) (.prod .arg c)) w

def uniAlgorithm (F : Ask) (p : Poly) (C : Circuit) :=
  let m := p.eval (size C)
  timedSolve C F unary m 0 0 (unaryBits m)

-- 不假设未知门值可计算。算法仅调用实际归约函数 F。
theorem poly_search {p : Poly} (h : Reduces P unary F) (mono : Up P) (small : Bounded p F) :
    ∀ C, Correct C (uniAlgorithm F p C).1 ∧
      (uniAlgorithm F p C).2≤(fullClock p).eval (size C) := by
  intro C
  let m := p.eval (size C)
  obtain ⟨r,bound⟩ := small.lim C
  obtain ⟨ok,clock⟩ := unary_clock h mono bound r
  refine ⟨ok,Nat.le_trans clock ?_⟩
  change traceBound C.vars m (2*m+2) (4*m+2) ≤ traceBound (size C) m (2*m+2) (4*m+2)
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ (vars_le C)) _) _

-- 双二进制归约若其输出在每个残余电路上受剩余变量数控制。
def variableBound (C : Circuit) (F : Ask) (A b B : Nat) :=
  ∀ E, size E≤size C → ∀ z∈F E, z.word.length ≤ A*E.vars^B+b
def schedule (v A b B j : Nat) := A*(v-j)^B+b

theorem scheduled (h : variableBound C F A b B) :
    levelBound C F (schedule C.vars A b B) := by
  intro j _ x hx z hz
  simpa [restrict,schedule,hx] using (h _ (size_restrict C x) _ hz)
theorem depth_cap (v A b B s a j : Nat) :
    depths (schedule v A b B) s a j≤A*v^B+b+s+a+1 := by
  have e := Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.sub_le v j) B)
  unfold depths schedule
  have := Nat.div_le_self (A*(v-j)^B+b+s+a) (a+1)
  omega

def linearExponent (v A b a s : Nat) := (A*v+(b+s+2*a+1))/(A+(a+1))
def variableAlgorithm (C : Circuit) (F : Ask) (L A b B a s : Nat) :=
  timedSolve C F binary L a s (depths (schedule C.vars A b B) s a)

theorem binary_clock (h : Reduces (threshold D) binary F) (lo : Lower D a s)
    (bound : lengthBound C F L) (row : RowsBound C F H) (step : variableBound C F A b 1) :
    let solver := variableAlgorithm C F L A b 1 a s
    Correct C solver.1 ∧ solver.2 ≤
      traceBound C.vars H (A*C.vars+b+s+a+1) (2^(linearExponent C.vars A b a s)) := by
  obtain ⟨ok,fw⟩ := binary_search C _ h lo bound (scheduled step)
  dsimp only [variableAlgorithm]
  rw [timed_solve_eq]
  refine ⟨ok,trace_cost row ?_ ?_⟩
  · intro j _
    simpa using depth_cap C.vars A b 1 s a j
  intro j hj
  have eq := Nat.mul_div_le (A*(C.vars-j)+b+s+a) (a+1)
  have small : (a+1)*depths (schedule C.vars A b 1) s a j≤
      A*(C.vars-j)+(b+s+2*a+1) := by
    unfold depths schedule
    rw [Nat.pow_one,Nat.mul_succ]
    omega
  have res := balance (Nat.succ_pos _) small (fw j hj).1 (fw j hj).2.1
  rw [Nat.add_sub_of_le hj] at res
  exact res

theorem binary_saving (h : Reduces (threshold D) binary F) (lo : Lower D a s)
    (bound : lengthBound C F L) (row : RowsBound C F H) (step : variableBound C F A b B)
    (hr : r<C.vars) (saving : A*r^B+b+s+a≤(a+1)*(C.vars-r-1)) :
    let solver := variableAlgorithm C F L A b B a s
    Correct C solver.1 ∧ solver.2 ≤
      traceBound C.vars H (A*C.vars^B+b+s+a+1) (2^(C.vars-r)) := by
  obtain ⟨ok,fw⟩ := binary_search C _ h lo bound (scheduled step)
  dsimp only [variableAlgorithm]
  rw [timed_solve_eq]
  refine ⟨ok,trace_cost row (fun j _ => depth_cap _ _ _ _ _ _ _) ?_⟩
  intro j hj
  refine savings (Nat.add_sub_of_le hj) (Nat.le_of_lt hr) ?_ (fw j hj).1 (fw j hj).2.1
  intro small
  have le := Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.le_of_lt small) B)
  have div : (A*(C.vars-j)^B+b+s+a)/(a+1)≤C.vars-r-1 :=
    Nat.div_le_of_le_mul (by omega)
  unfold depths schedule
  omega

end SizeGate
#print axioms SizeGate.poly_search
#print axioms SizeGate.binary_clock
#print axioms SizeGate.binary_saving
