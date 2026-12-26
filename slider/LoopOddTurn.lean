-- SPDX-License-Identifier: MIT
import LoopOddEmbed

/-!
重复一行或一列的单步平移 n 次后回到原盘。
当 n 为奇数时，这个恒等关系迫使该步符号为偶。
-/
namespace LoopLock.Odd
open Choice SlideCore.Finishing
variable {n : Int} {P : Board} {w : Word}

def make (n : Int) (w : Word) : Board := fun p => canon n (run n p w)
def parity (n : Int) (P : Board) := sign (region n) (extend n P)
def bit (n : Int) (w : Word) := parity n (make n w)

theorem make_perm (pos : 0<n) (w : Word) : BoardPerm n (make n w) :=
  (show Reaches n (make n w) w from fun _ _ => rfl).perm pos

theorem make_cons (n : Int) (s : Step) (w : Word) :
    make n (s::w)=make n w ∘ make n [s] := by
  funext p
  exact (run_canon n (act n s p) w).symm

theorem bit_cons (pos : 0<n) (s : Step) (w : Word) :
    bit n (s::w)=Bool.xor (bit n w) (bit n [s]) := by
  unfold bit parity
  rw [make_cons n s w,extend_comp _ (make_perm pos [s])]
  exact compose (extended_inj (make_perm pos w)) (extended_inj (make_perm pos [s]))
    (supported _ _) (supported _ _)

theorem make_eq (h : Reaches n P w) : extend n (make n w)=extend n P :=
  extend_agree h

theorem bit_id (h : Reaches n id w) : bit n w=false := by
  rw [bit,parity,make_eq h,extend_id,even_id]

theorem empty (n : Int) : bit n []=false :=
  bit_id (fun _ hp => canon_eq hp)

def repeatStep (s : Step) : Nat → Word
  | 0 => []
  | k+1 => s::repeatStep s k

theorem driftH (n : Int) (p : Cell) (r : Int) (b : Bool) (k : Nat) :
    run n p (repeatStep (.H r b) k) =
      (p.1,if p.1%n=r%n then p.2+(k:Int)*unit b else p.2) := by
  induction k generalizing p with
  | zero => simp [repeatStep,run]
  | succ k ih =>
    rw [repeatStep,run,ih]
    by_cases e : p.1%n=r%n <;> simp [act,e,Int.add_mul] <;> omega

theorem driftV (n : Int) (p : Cell) (r : Int) (b : Bool) (k : Nat) :
    run n p (repeatStep (.V r b) k) =
      (if p.2%n=r%n then p.1+(k:Int)*unit b else p.1,p.2) := by
  induction k generalizing p with
  | zero => simp [repeatStep,run]
  | succ k ih =>
    rw [repeatStep,run,ih]
    by_cases e : p.2%n=r%n <;> simp [act,e,Int.add_mul] <;> omega

theorem full_mod (n a : Int) (b : Bool) : (a+n*unit b)%n=a%n := by
  cases b
  · have e : a+n*unit false+n=a := by simp [unit]; omega
    exact (Int.add_emod_self (a:=a+n*unit false) (b:=n)).symm.trans (congrArg (fun z => z%n) e)
  simp [unit,Int.add_emod_self]

theorem lap (pos : 0<n) (s : Step) : Reaches n id (repeatStep s n.toNat) := by
  intro p hp
  refine Eq.trans ?_ (canon_eq hp)
  cases s with
  | H r b =>
    rw [driftH,Int.toNat_of_nonneg (by omega)]
    by_cases e : p.1%n=r%n <;> simp [canon,e,full_mod]
  | V r b =>
    rw [driftV,Int.toNat_of_nonneg (by omega)]
    by_cases e : p.2%n=r%n <;> simp [canon,e,full_mod]

theorem bit_odd (pos : 0<n) (s : Step) (k : Nat) :
    bit n (repeatStep s (2*k+1))=bit n [s] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1)+1=2*k+1+1+1 by omega,repeatStep,repeatStep]
    rw [bit_cons pos,bit_cons pos s (repeatStep s (2*k+1)),ih]
    cases bit n [s] <;> rfl

theorem bit_step (pos : 0<n) (odd : n%2=1) (s : Step) : bit n [s]=false := by
  have e : 2*(n.toNat/2)+1=n.toNat := by
    have := Int.toNat_of_nonneg (a:=n) (by omega)
    omega
  rw [←bit_odd pos s (n.toNat/2),e]
  exact bit_id (lap pos s)

theorem bit_word (pos : 0<n) (odd : n%2=1) (w : Word) : bit n w=false := by
  induction w with
  | nil => exact empty n
  | cons s w ih =>
    rw [bit_cons pos,ih,bit_step pos odd]
    rfl

theorem even (pos : 0<n) (odd : n%2=1) (h : Reaches n P w) : parity n P=false := by
  rw [parity,←make_eq h]
  exact bit_word pos odd w

theorem reverse_table {U : Board} (pos : 0<n) (h : Reaches n P w)
    (u : Table n P U) : Reaches n U (undo w) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := (h.perm pos).surj _ hp
  exact (h.solve _ hq).trans (u.2 _ hq).symm

theorem even_table {U : Board} (pos : 0<n) (odd : n%2=1) (h : Reaches n P w)
    (u : Table n P U) : parity n U=false :=
  even pos odd (reverse_table pos h u)

#print axioms bit_cons
#print axioms lap
#print axioms bit_step
#print axioms bit_word
#print axioms even
#print axioms even_table

end LoopLock.Odd
