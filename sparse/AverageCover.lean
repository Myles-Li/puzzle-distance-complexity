-- 把每种稀缺及过量检验按有限索引求并，无需各检验独立。
import sparse.AverageCost
namespace Ticket
open SlideCore SharedGrid Freight SharedLine Rated MultiMatch ExactShift
open SampleFlux (Cut Roster Test)
variable {n N i j M k b R s J W L a d r t u x y h c D : Nat}
    {A : Board} {B : Nat → Board}

def Reliable (d M : Nat) (B : Nat → Board) (P : Board → Prop) (count : Nat) :=
  2^d*total M (fun i => indicator (¬P (B i))) ≤ M*count

namespace Reliable
variable {P Q : Board → Prop}

theorem mono (e : Reliable d M B P x) (f : ∀ A, P A → Q A) :
    Reliable d M B Q x := by
  refine Nat.le_trans (Nat.mul_le_mul_left _ (total_mono _ ?_)) e
  intro i _
  by_cases q : Q (B i)
  · rw [no (fun z => z q)];exact Nat.zero_le _
  rw [yes q,yes (fun z => q (f _ z))];exact Nat.le_refl _

theorem pair (e : Reliable d M B P x) (f : Reliable d M B Q y) :
    Reliable d M B (fun A => P A ∧ Q A) (x+y) := by
  have z (U V : Prop) : indicator (¬(U ∧ V)) ≤ indicator (¬U)+indicator (¬V) := by
    by_cases a : U <;> by_cases b : V <;> simp [a,b,indicator]
  refine Nat.le_trans (Nat.mul_le_mul_left _ (total_mono _ (fun _ _ => z _ _))) ?_
  rw [total_add,Nat.mul_add,Nat.mul_add M]
  exact Nat.add_le_add e f

theorem range (L : Nat) (P : Nat → Board → Prop)
    (e : ∀ i, i<L → Reliable d M B (P i) x) :
    Reliable d M B (fun A => ∀ i, i<L → P i A) (L*x) := by
  have z (A : Board) : indicator (¬∀ i, i<L → P i A) ≤ total L (fun i => indicator (¬P i A)) := by
    by_cases h : ∀ i, i<L → P i A
    · rw [no (fun t => t h)];exact Nat.zero_le _
    rw [yes h]
    apply Nat.lt_of_not_ge
    intro b
    apply h
    intro i hi
    apply Classical.byContradiction
    intro neg
    have p := Nat.le_trans (value_below i hi) b

    rw [yes neg] at p
    omega
  refine Nat.le_trans (Nat.mul_le_mul_left _ (total_mono _ (fun i _ => z (B i)))) ?_
  rw [transpose M L (fun i j => indicator (¬P j (B i))),←total_mul,
    Nat.mul_left_comm M L,←total_const L (M*x)]
  exact total_mono _ e

theorem few (roster : Roster (Regular n) M B) (q : Cut)
    (pos : 0<q.center n) (cost : 3*((n*n)*(c+d))≤q.center n) :
    Reliable d M B (fun A => c≤q.count n A) 1 := by
  unfold Reliable
  rw [Nat.mul_one]
  refine Nat.le_trans (Nat.mul_le_mul_left _ (total_mono _ ?_))
    (Test.rare roster (Test.few q c pos cost))
  intro i _
  simp only [Test.fault, SampleFlux.left]
  unfold indicator;split <;> split <;> omega

theorem many (roster : Roster (Regular n) M B) (q : Cut)
    (pos : 0<q.center n) (cost : 4*q.center n≤3*((n*n)*(t+1))) (high : t+3*d≤W+1) :
    Reliable d M B (fun A => q.count n A≤W) 1 := by
  unfold Reliable
  rw [Nat.mul_one]
  refine Nat.le_trans (Nat.mul_le_mul_left _ (total_mono _ ?_))
    (Test.rare roster (Test.many q t pos cost (k:=d)))
  intro i _
  simp only [Test.fault,SampleFlux.right]
  unfold indicator;split <;> split <;> omega

theorem discard (e : Reliable d M B P x) (wide : L*x≤2^d) :
    L*total M (fun i => indicator (¬P (B i))) ≤ M := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (show 0<2 by omega) (n:=d))
  rw [Nat.mul_left_comm _ L]
  refine Nat.le_trans (Nat.mul_le_mul_left _ e) ?_
  rw [Nat.mul_left_comm L M,Nat.mul_comm (2^d)]
  exact Nat.mul_le_mul_left _ wide

#print axioms discard
end Reliable
end Ticket
