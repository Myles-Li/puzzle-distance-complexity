-- SPDX-License-Identifier: MIT
import GridPlay

/-!
指数多个伪极小、线性势垒、精确的纯数值预言机代价同时成立。
这里的指数参数 m 是隐藏位数。每份题面仅有 54m 个格子给出不同选项，
其余格子和最终的右下角目标空格皆固定。
-/
namespace Grid.Dense
open Physical PuzzleLogic SwitchCost
variable {m k : Nat} {p : Panel (width m)}

def terrain (m : Nat) := compile (script m)
def instanceOf (t : Bits m) := mask (terrain m) t
def span (m : Nat) := degreeFive (width m) m (bound m)

theorem ready (pos : 0<m) : Ready (terrain m) :=
  ⟨pos,(compile_ok (script m)).2.1,(compile_ok (script m)).2.2⟩

theorem scale (m : Nat) : (terrain m).side ≤ span m := by
  apply Nat.le_trans (compile_ok (script m)).1
  let a := 21+3*(width m+m+1)+156*(script m).size
  let b := 21+3*(width m+m+1)+156*bound m
  have order : a ≤ b := Nat.add_le_add_left (Nat.mul_le_mul_left 156 (cost m)) _
  have sq := Nat.mul_le_mul order order
  have cross : 500+100*a+200*(a*a) ≤ 500+100*b+200*(b*b) := by omega
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ sq)) (Nat.add_le_add_right (Nat.mul_le_mul_left _ cross) _))

structure Landscape (p : Panel (width m)) : Prop where
  small : p.side ≤ span m
  legal : ∀ t, (mask p t).Legal (18*m)
  exact : ∀ t w, Exact p.rule (select p t w) (answer p.base t w)
  cover : ∀ t, Cube (select p t) (mask p t).fill
  near : ∀ t w u, Number (fun x => select p t w x ≠ select p t u x) (3*distance w u)
  best : ∀ t, Exact p.rule (select p t (code t)) p.base
  alone : ∀ t A, (mask p t).fill A → (Within p.rule A p.base ↔ A = select p t (code t))
  count : ∀ t, Number (fun A => (mask p t).fill A ∧ Valley.FalseMinimum (mask p t) A) (2^m-1)
  depth : ∀ t A, (mask p t).fill A → Valley.FalseMinimum (mask p t) A →
    Ready.Wall (mask p t) m A

theorem landscape (pos : 0<m) : Landscape (terrain m) := by
  have h := ready pos
  exact ⟨scale m,fun t => Face.legal h.physical (suffix t),h.exact_answer,h.cube,
    fun t => Face.locality _ (suffix t),h.zero,h.only,h.count,h.wall⟩

abbrev Oracle (m : Nat) := Bits m → Point m → Nat
def Accurate (p : Panel (width m)) (o : Oracle m) :=
  ∀ t w, Exact p.rule (select p t w) (o t w)

theorem accurate_iff (h : Landscape p) (o : Oracle m) : Accurate p o ↔ o = answer p.base := by
  constructor
  · intro spec
    exact funext (fun t => funext (fun w => (spec t w).unique (h.exact t w)))
  rintro rfl
  exact h.exact

def succeeds (p : Panel (width m)) (o : Oracle m) (t : Bits m) (d : Play m k) :=
  decide (o t (d.run (o t)) = p.base)

theorem solved (h : Landscape p) {o : Oracle m} (ok : Accurate p o) (t : Bits m)
    (d : Play m k) :
    succeeds p o t d = true ↔ Within p.rule (select p t (d.run (o t))) p.base := by
  rw [succeeds,decide_eq_true_eq,(ok _ _).threshold,(accurate_iff h o).mp ok,answer]
  omega

#print axioms landscape
#print axioms solved

theorem query_bound (pos : 0<m) (o : Oracle m) (ok : Accurate (terrain m) o)
    (d : Play m k) (always : ∀ t, succeeds (terrain m) o t d = true) : 2^m ≤ k+1 := by
  rw [(accurate_iff (landscape pos) o).mp ok] at always
  exact Play.lower pos (terrain m).base d always

theorem query_optimal (pos : 0<m) : ∃ d : Play m (2^m-1),
    ∀ o, Accurate (terrain m) o → ∀ t, succeeds (terrain m) o t d = true := by
  obtain ⟨d,yes⟩ := Play.sharp pos (terrain m).base
  refine ⟨d,?_⟩
  intro o ok
  rw [(accurate_iff (landscape pos) o).mp ok]
  exact yes

def successes (p : Panel (width m)) (o : Oracle m) (ds : List (Play m k)) (t : Bits m) :=
  Valley.hits (succeeds p o t) ds

theorem random_bound (pos : 0<m) (o : Oracle m) (ok : Accurate (terrain m) o)
    (ds : List (Play m k)) (live : 0 < ds.length)
    (a b : Nat) (chance : ∀ t, a*ds.length ≤ b*successes (terrain m) o ds t) :
    a*2^m ≤ b*(k+1) := by
  rw [(accurate_iff (landscape pos) o).mp ok] at chance
  exact Play.randomized pos (terrain m).base ds live a b chance

theorem random_optimal (pos : 0<m) (k : Nat) (room : k+1 ≤ 2^m) :
    ∃ ds : List (Play m k), ds.length = 2^m ∧
      ∀ o, Accurate (terrain m) o → ∀ t, k+1 ≤ successes (terrain m) o ds t := by
  obtain ⟨ds,size,yes⟩ := Play.random_sharp pos k (terrain m).base room
  refine ⟨ds,size,?_⟩
  intro o ok
  rw [(accurate_iff (landscape pos) o).mp ok]
  exact yes

#print axioms query_bound
#print axioms query_optimal
#print axioms random_bound
#print axioms random_optimal

end Grid.Dense
