-- SPDX-License-Identifier: MIT
-- 每调用一次候选机向前走一步，收一单位，再按表长上界收取查表费用。
-- 计量中的一次调用须由给定归约有效实现，内含的图灵机时间另计。
import AdapSearch
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
namespace SizeGate.Adaptive
open Threshold Mode
variable {D : Nat → Nat} {p q t : Poly} {c L N z : Nat} {G : Generator} {C : Circuit}

def steps (T : Table) (M : Machine) : Nat → Bits → Nat
  | 0,_ => 0
  | j+1,h =>
    1+T.length+
      match M h with
      | .stop _ => 0
      | .ask w =>
        match parse unary w with
        | none => steps T M j (false::h)
        | some (n,k) =>
          match get T n with
          | none => 0
          | some d => steps T M j (decide (d≤k)::h)

theorem steps_le (T : Table) (M : Machine) (j : Nat) (h : Bits) :
    steps T M j h≤j*(1+T.length) := by
  induction j generalizing h with
  | zero => simp [steps]
  | succ j ih =>
    rw [steps,Nat.succ_mul,Nat.add_comm (j*(1+T.length))]
    apply Nat.add_le_add_left
    split
    · exact Nat.zero_le _
    split
    · exact ih _
    split
    · exact Nat.zero_le _
    exact ih _

def runPrice (G : Generator) (p q t : Poly) (c : Nat) (C B : Circuit) (z : Nat) :=
  2+c+steps (guess p q c C z) (G B) (t.eval (size B)) []
def perKey (t : Poly) (c : Nat) (C : Circuit) :=
  2+c+t.eval (size C)*(1+c)
def scan {X : Type} (cost : X → Nat) : List X → Nat
  | [] => 0
  | x::xs => cost x+scan cost xs

theorem scan_le {X : Type} (f : X → Nat) {b : Nat} (lim : ∀ x, f x≤b) (xs : List X) :
    scan f xs≤xs.length*b := by
  induction xs with
  | nil => simp [scan]
  | cons x xs ih =>
    rw [scan,List.length_cons,Nat.succ_mul,Nat.add_comm (xs.length*b)]
    exact Nat.add_le_add (lim _) ih

theorem price_le (G : Generator) (p q t : Poly) (c : Nat) (C : Circuit) (x : Bits) (z : Nat) :
    runPrice G p q t c C (restrict C x) z≤perKey t c C := by
  have e : (guess p q c C z).length≤c := table_len _ _ _ _
  unfold runPrice perKey
  exact Nat.add_le_add_left (Nat.le_trans (steps_le _ _ _ _) (Nat.mul_le_mul
    (t.inc (size_restrict C x)) (Nat.add_le_add_left e 1))) _

def makeRows (G : Generator) (p q t : Poly) (c : Nat) (C : Circuit) (x : Bits) :=
  scan (runPrice G p q t c C (restrict C x)) (enumerate (total p q c C))
def priceH (p q t : Poly) (c : Nat) (C : Circuit) := total p q c C*perKey t c C

theorem create_le (G : Generator) (p q t : Poly) (c : Nat) (C : Circuit) (xs : List Bits) :
    scan (makeRows G p q t c C) xs≤priceH p q t c C*xs.length := by
  rw [Nat.mul_comm]
  apply scan_le
  intro x
  have g := scan_le _ (price_le G p q t c C x) (enumerate (total p q c C))
  rw [enum_len] at g
  exact g
theorem price_ge (p q t : Poly) (c : Nat) (C : Circuit) :
    total p q c C≤priceH p q t c C := by
  change total p q c C≤total p q c C*(2+c+t.eval (size C)*(1+c))
  exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_trans (by decide : 1≤2) (Nat.le_add_right 2 c)) (Nat.le_add_right _ _)))

theorem rows_le (G : Generator) (p q t : Poly) (c : Nat) (C : Circuit) (j : Nat) (xs : List Bits) :
    (queries (rows G p q t c C j) xs).length≤priceH p q t c C*xs.length := by
  induction xs with
  | nil => simp [queries]
  | cons x xs ih =>
    rw [queries,List.length_append,List.length_map,List.length_cons,Nat.mul_succ]
    exact Nat.le_trans (Nat.add_le_add (Nat.le_trans (rows_count _ _ _ _ _ _ _ _) (price_ge _ _ _ _ _)) ih)
      (Nat.le_of_eq (Nat.add_comm _ _))

-- 建表成本与桶中每条记录的收费并列，合并上界可复用 SizeClock 的 quota。
def measured (G : Generator) (p q t : Poly) (c : Nat) (C : Circuit) :
    Nat → List Bits × Nat
  | 0 => ([[]],1)
  | j+1 =>
    let prev := measured G p q t c C j
    let children := expand (child false j) (child true j) prev.1
    let qs := queries (rows G p q t c C (j+1)) children
    let win := timedBucket (depth p q c C (j+1)) 0 qs
    (if children.length≤win.1.length then children else win.1,
     prev.2+1+prev.1.length+2*children.length+scan (makeRows G p q t c C) children+win.2)

theorem measured_eq (G : Generator) (p q t : Poly) (c : Nat) (C : Circuit) (j : Nat) :
    (measured G p q t c C j).1=layer G p q t c C j := by
  unfold layer
  induction j with
  | zero => rfl
  | succ j ih => simp only [measured,frontier,prune,ih,timed_eq]

def timed (G : Generator) (p q t : Poly) (c : Nat) (C : Circuit) :=
  let o := measured G p q t c C C.vars
  (takeWitness C o.1,o.2+o.1.length)
theorem timed_eqM (G : Generator) (p q t : Poly) (c : Nat) (C : Circuit) :
    (timed G p q t c C).1=solveM G p q t c C := by
  simp only [timed,measured_eq,solveM]

end SizeGate.Adaptive
#print axioms SizeGate.Adaptive.steps_le
#print axioms SizeGate.Adaptive.create_le
#print axioms SizeGate.Adaptive.rows_le
#print axioms SizeGate.Adaptive.measured_eq
#print axioms SizeGate.Adaptive.timed_eqM
