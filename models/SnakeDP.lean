-- SPDX-License-Identifier: MIT
-- 随盘边计算的偶数精确超额。取 2b 的倍数消去二次阈值的奇偶障碍。
import SnakeBatch
namespace MDFlow.Input.Pair
open ClearRows Parking OptimalSearch Belt.Reversed MDPad MDStair
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
variable {f g : Raw} (u : Three f) (v : Three g)
abbrev duo (u : Three f) (v : Three g) := instanceOf 0 f g u v

theorem error_iff : (duo u v).errors=1 ↔ Sat f ∧ ¬Sat g :=
  ((duo u v).iffof 1).symm.trans (fixed 0 f g u v)

theorem absolute (E : (duo u v).Expansion) :
    E.optimal (E.sum+2*(E.t+1)) ↔ Sat f ∧ ¬Sat g :=
  (E.exact_iff 1).trans (error_iff u v)

theorem yes_word (E : (duo u v).Expansion) :
    Track E.board E.word (rowGoal E.N) ∧ E.word.length=E.sum+2*(E.t+1)+2 := by
  refine ⟨E.word_ok.1,?_⟩
  rw [E.word_ok.2]
  omega

theorem width (B : Batch 2) : 64≤4*B.side := by
  simp only [Batch.side,span,Batch.step]
  omega

theorem exact_length : (duo u v).side=11016*(f.length+g.length)+16330 := by
  simp only [duo,instanceOf,Batch.side,span,Batch.step]
  omega

def enlarged (N t : Nat) (s : 4*(duo u v).side≤N) (r : 256*t≤N*N) :
    (duo u v).Expansion :=
  ⟨N,t,Nat.le_trans (width _) s,s,r⟩

def side (b : Nat) (B : Batch 2) := 2*b*(2*B.side)
def shift (a b : Nat) (B : Batch 2) := a*(2*B.side*side b B)-1

theorem proper (B : Batch 2) {b : Nat} (h : 0<b) : 4*B.side≤side b B := by
  unfold side
  have m := Nat.mul_le_mul_right (2*B.side) (show 2≤2*b by omega)
  exact Nat.le_trans (by omega) m

theorem amount (B : Batch 2) {a b : Nat} (p : 0<a) (q : 0<b) :
    Area.quota a b (side b B)=2*(shift a b B+1) := by
  have n := width B
  have low := proper B q
  have pos := Nat.mul_pos p (Nat.mul_pos (show 0<2*B.side by omega)
    (show 0<side b B by omega))
  have sq : side b B*side b B=(2*B.side*side b B)*(2*b) := by
    rw [Nat.mul_comm _ (2*b),← Nat.mul_assoc]
    rfl
  rw [Area.quota,sq,←Nat.mul_assoc,←Nat.mul_assoc,Nat.mul_div_cancel _ q,
      shift,Nat.sub_add_cancel pos,Nat.mul_comm]
  
def quad (a b : Nat) (p : 0<a) (h : 128*a≤b) : (duo u v).Expansion :=
  let q : 0<b := by omega
  enlarged u v (side b (duo u v)) (shift a b (duo u v)) (proper _ q)
    (by
      have t : Area.fits (side b (duo u v)) (Area.quota a b (side b (duo u v))) :=
        Area.fraction q h _
      rw [amount _ p q,Area.fits] at t
      omega)

theorem quadratic (a b : Nat) (p : 0<a) (h : 128*a≤b) :
    let E := quad u v a b p h
    E.optimal (E.sum+Area.quota a b E.N) ↔ Sat f ∧ ¬Sat g := by
  let E := quad u v a b p h
  have eq : Area.quota a b E.N=2*(E.t+1) := amount (duo u v) p (by omega : 0<b)
  change E.optimal _ ↔ _
  rw [eq]
  exact absolute u v E

#print axioms absolute
#print axioms yes_word
#print axioms quadratic
end MDFlow.Input.Pair
