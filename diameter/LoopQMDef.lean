-- SPDX-License-Identifier: MIT
-- 每一位与首块指定位置比较。两条分支各用两个蕴含式，都只占三个文字。
import LoopQMDist
namespace LoopLock.Quant.Middle
open Guard (Val hamming count count_cut count_congr count_const)
open SAT (Raw Clause Literal Three)
set_option maxHeartbeats 900000
variable {q d : Nat}
open Guard (flag helper holds valid_cons holds_cons)

def sign (q d j : Nat) (b : Bool) := if j<d*q then b else !b
def arm (j : Nat) (b : Bool) := if b then helper j else flag (2*j+1)
def gate (j : Nat) := flag (2*j)
def rule (src pos : Int) (b : Bool) (dst : Int) : Clause :=
  [(src,false),(pos,!b),(dst,true)]

def lines (q d j : Nat) (b : Bool) (cs : Raw) :=
  rule (gate j) (↑(j%q)) b (arm j b) ::
  rule (arm j b) (↑j) (sign q d j b) (gate (j+1)) :: cs

def chain (q d : Nat) : Nat → Raw
  | 0 => [[(gate 0,true)]]
  | j+1 => lines q d j false (lines q d j true (chain q d j))

def wrap (cs : Raw) (q d : Nat) : Raw :=
  chain q d (dim q d) ++ Guard.body q (dim q d) (dim q d) cs

theorem lines_three {cs : Raw} (h : Three cs) (q d j : Nat) (b : Bool) :
    Three (lines q d j b cs) := by
  intro c m
  rw [lines,List.mem_cons,List.mem_cons] at m
  rcases m with rfl|rfl|m
  · exact Nat.le_refl _
  · exact Nat.le_refl _
  exact h c m

theorem chain_spec (q d k : Nat) : Three (chain q d k) ∧ (chain q d k).length=4*k+1 := by
  induction k with
  | zero =>
    refine ⟨?_,rfl⟩
    intro c m
    simp [chain] at m
    subst c
    decide
  | succ k ih =>
    exact ⟨lines_three (lines_three ih.1 _ _ _ _) _ _ _ _,
      by simp only [chain,lines,List.length_cons,ih.2]; omega⟩

theorem three {cs : Raw} (h : Three cs) (q d : Nat) : Three (wrap cs q d) := by
  intro c m
  exact (mem_cat.mp m).elim ((chain_spec q d _).1 c) (Guard.body_three h q _ _ c)

theorem length (cs : Raw) (q d : Nat) :
    (wrap cs q d).length=2*cs.length+4*dim q d+1 := by
  rw [wrap,List.length_append,(chain_spec q d _).2,Guard.body_len]; omega

theorem rule_iff (v : Val) (src pos : Int) (b : Bool) (dst : Int) :
    holds v (rule src pos b dst) ↔ (v src=true → v pos=b → v dst=true) := by
  simp only [rule,holds_cons]
  have z : ¬holds v [] := by simp [holds]
  cases v src <;> cases v pos <;> cases b <;> cases v dst <;> simp [z]

def Check (v : Val) (q d j : Nat) (b : Bool) :=
  (v (gate j)=true → v (↑(j%q))=b → v (arm j b)=true) ∧
  (v (arm j b)=true → v j=sign q d j b → v (gate (j+1))=true)

theorem lines_iff (v : Val) (q d j : Nat) (b : Bool) (cs : Raw) :
    Valid (lines q d j b cs) v ↔ Check v q d j b ∧ Valid cs v := by
  rw [lines,valid_cons,valid_cons,rule_iff,rule_iff,Check,and_assoc]

theorem chain_step (v : Val) (q d j : Nat) :
    Valid (chain q d (j+1)) v ↔
    Valid (chain q d j) v ∧ ∀ b, Check v q d j b := by
  rw [chain,lines_iff,lines_iff]
  constructor
  · rintro ⟨f,t,a⟩
    exact ⟨a,fun b => by cases b; exact f; exact t⟩
  exact fun h => ⟨h.2 false,h.2 true,h.1⟩

theorem read_at (y : Guard.Word (dim q d)) {j : Nat} (h : j<q) :
    Guard.get (read y) j=Guard.get y j := by
  rw [Guard.get,dif_pos h]
  rfl

theorem expected_at (y : Guard.Word (dim q d)) {j : Nat} (h : j<dim q d) :
    expected d (read y) j=sign q d j (Guard.get y (j%q)) := by
  rw [expected,read_at y (valid_mod h)]
  rfl

theorem forces (hd : 1≤d) (y : Guard.Word (dim q d)) {v : Val}
    (e : ∀ i : Fin (dim q d), v i.val=y i)
    (a : Matches y) (k : Nat) (u : k≤dim q d) (h : Valid (chain q d k) v) :
    v (gate k)=true := by
  have readVal : ∀ i : Nat, i<dim q d → v i=Guard.get y i := by
    intro i hi
    rw [Guard.get,dif_pos hi]
    exact e ⟨i,hi⟩
  induction k with
  | zero =>
    obtain ⟨p,m,t⟩ := h _ (List.mem_cons_self _ _)
    have eq : p=(gate 0,true) := by simpa using m
    subst p; exact t
  | succ k ih =>
    obtain ⟨b,t⟩ := (chain_step _ _ _ _).mp h
    have lt : k<dim q d := by omega
    have m := valid_mod lt
    have z := dim_lb q hd
    have small : k%q<dim q d := by unfold dim; omega
    have w := t (Guard.get y (k%q))
    exact w.2 (w.1 (ih (by omega) b) (readVal _ small))
      ((readVal _ lt).trans ((a k lt).trans (expected_at y lt)))

end LoopLock.Quant.Middle
#print axioms LoopLock.Quant.Middle.three
#print axioms LoopLock.Quant.Middle.length
#print axioms LoopLock.Quant.Middle.forces

