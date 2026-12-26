-- SPDX-License-Identifier: MIT
import GridShift

/-!
一个完整的显式补全地形和对应的纯数值预言机定理。
真实最小值、局部极小点数、最坏提问数及有限随机成功率都精确给出。
公式与盘面公共部分仅依赖 m，不用为各隐藏目标另选几何或阈值。
-/
namespace Grid.Valley
open PuzzleLogic SwitchCost Physical
variable {m k : Nat} {p : Panel (width m)}

def terrain (m : Nat) : Panel (width m) := compile (script m)
def boardPair (t : Bits m) := mask (terrain m) t

def bound (m : Nat) := degreeFive (width m) 0 (m*14+1)

theorem scale (m : Nat) : (terrain m).side ≤ bound m := by
  apply Nat.le_trans (compile_ok (script m)).1
  let a := 21+3*(width m+0+1)+156*(script m).size
  let b := 21+3*(width m+0+1)+156*(m*14+1)
  have order : a ≤ b := Nat.add_le_add_left (Nat.mul_le_mul_left 156 (size m)) _
  have sq := Nat.mul_le_mul order order
  have cross : 500+100*a+200*(a*a) ≤ 500+100*b+200*(b*b) := by omega
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ sq)) (Nat.add_le_add_right (Nat.mul_le_mul_left _ cross) _))

structure Landscape (p : Panel (width m)) : Prop where
  small : p.side ≤ bound m
  legal : ∀ t, (mask p t).Legal (TripleSize m)
  exact : ∀ t w, Exact p.rule (select p t w) (answer p.base t w)
  cover : ∀ t, Cube (select p t) (mask p t).fill
  near : ∀ t w u, Number (fun x => select p t w x ≠ select p t u x) (3*distance w u)
  best : ∀ t, Exact p.rule (select p t (copies t)) p.base
  alone : ∀ t A, (mask p t).fill A → (Within p.rule A p.base ↔ A = select p t (copies t))
  false_count : ∀ t, Number (fun A => (mask p t).fill A ∧ FalseMinimum (mask p t) A) (2^m-1)
  height : ∀ t A, (mask p t).fill A → FalseMinimum (mask p t) A →
    Exact p.rule A (p.base+2) ∧ ∀ B, (mask p t).fill B → Nearby A B →
      Exact p.rule B (p.base+4)

theorem landscape (m : Nat) : Landscape (terrain m) := by
  obtain ⟨_,h,v⟩ := compile_ok (script m)
  refine ⟨scale m,legal h,exact_answer h v,?_,locality _,?_,?_,number h v,trap_price h v⟩
  · intro t
    rw [fill]
    exact cube h t
  · intro t
    have d := exact_answer h v t (copies t)
    rw [(zero_cost _ _ _).mpr rfl] at d
    exact d
  intro t A ok
  rw [fill] at ok
  exact optimum h v t A ok

abbrev Oracle (m : Nat) := Bits m → Query m → Nat
def Accurate (p : Panel (width m)) (o : Oracle m) :=
  ∀ t w, Exact p.rule (select p t w) (o t w)

theorem accurate_iff (h : Landscape p) (o : Oracle m) : Accurate p o ↔ o = answer p.base := by
  constructor
  · intro spec
    exact funext (fun t => funext (fun w => (spec t w).unique (h.exact t w)))
  rintro rfl
  exact h.exact

def found (p : Panel (width m)) (o : Oracle m) (d : Strategy m k) (t : Bits m) :=
  Within p.rule (select p t (d.run (o t))) p.base

theorem found_iff (h : Landscape p) {o : Oracle m} (ok : Accurate p o)
    (d : Strategy m k) (t : Bits m) : found p o d t ↔ d.wins p.base t = true := by
  rw [(accurate_iff h o).mp ok,found,Strategy.solves]
  rw [h.alone _ _ ((h.cover t).ok _)]
  exact ⟨(h.cover t).one _ _,congrArg (select p t)⟩

theorem query_bound (m : Nat) (o : Oracle m) (ok : Accurate (terrain m) o)
    (d : Strategy m k) (always : ∀ t, found (terrain m) o d t) : 2^m ≤ k+1 :=
  Strategy.lower _ d (fun t => (found_iff (landscape m) ok d t).mp (always t))

theorem query_optimal (m : Nat) : ∃ d : Strategy m (2^m-1),
    ∀ o, Accurate (terrain m) o → ∀ t, found (terrain m) o d t := by
  obtain ⟨d,yes⟩ := Strategy.sharp m (terrain m).base
  exact ⟨d,fun _ ok t => (found_iff (landscape m) ok d t).mpr (yes t)⟩

#print axioms landscape
#print axioms accurate_iff
#print axioms found_iff
#print axioms query_bound
#print axioms query_optimal

def test (p : Panel (width m)) (o : Oracle m) (t : Bits m) (d : Strategy m k) :=
  decide (o t (d.run (o t)) = p.base)

theorem test_correct (h : Landscape p) {o : Oracle m} (ok : Accurate p o)
    (d : Strategy m k) (t : Bits m) : test p o t d = true ↔ found p o d t := by
  rw [found_iff h ok,(accurate_iff h o).mp ok]
  rfl

def successes (p : Panel (width m)) (o : Oracle m) (ds : List (Strategy m k)) (t : Bits m) :=
  hits (test p o t) ds

theorem random_bound (m : Nat) (o : Oracle m) (ok : Accurate (terrain m) o)
    (ds : List (Strategy m k)) (nonempty : 0 < ds.length)
    (a b : Nat) (chance : ∀ t, a*ds.length ≤ b*successes (terrain m) o ds t) :
    a*2^m ≤ b*(k+1) := by
  rw [(accurate_iff (landscape m) o).mp ok] at chance
  exact Strategy.randomized (terrain m).base ds nonempty a b chance

theorem random_optimal (m k : Nat) (room : k+1 ≤ 2^m) :
    ∃ ds : List (Strategy m k), ds.length = 2^m ∧
      ∀ o, Accurate (terrain m) o → ∀ t, successes (terrain m) o ds t = k+1 := by
  obtain ⟨ds,len,yes⟩ := Strategy.random_sharp m k (terrain m).base room
  refine ⟨ds,len,?_⟩
  intro o ok t
  rw [(accurate_iff (landscape m) o).mp ok]
  exact yes t

#print axioms test_correct
#print axioms random_bound
#print axioms random_optimal

end Grid.Valley
