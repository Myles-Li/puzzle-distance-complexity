-- SPDX-License-Identifier: MIT

-- 逐拍改变接受率时的首次命中。下面把所有在第 i 拍停住的质量单列，
-- 只把幸存部分推进到下一拍。停机条件可依赖初盘和时刻。
import TempPlenty
open OptimalSearch
namespace Geo.Basin.Temp.Rise
open Heat
set_option maxHeartbeats 1200000
noncomputable section
open Classical

variable {α : Type} {x y : α} {U V : List α} {t B i : Nat}

abbrev Schedule (α : Type) := Nat → Matrix α
abbrev Boundary (α : Type) := Nat → α → α → Prop

variable {T : Schedule α} {G H : Boundary α}

def safe (G : Boundary α) (i : Nat) (x y : α) (v : Nat) :=
  if G i x y then 0 else v

def live (V : List α) (T : Schedule α) (G : Boundary α) : Nat → Matrix α
  | 0 => unit
  | i+1 => fun x y => sum V (fun z => safe G i x z (live V T G i x z) * T (i+1) z y)

def paid (V : List α) (T : Schedule α) (G : Boundary α) (i : Nat) (x : α) :=
  sum V (fun y => if G i x y then live V T G i x y else 0)

def escape (V : List α) (T : Schedule α) (G : Boundary α) (i : Nat) (x : α) :=
  sum V (fun y => safe G i x y (live V T G i x y))

def spend (V : List α) (T : Schedule α) (G : Boundary α) (B : Nat) : Nat → α → Nat
  | 0,x => paid V T G 0 x
  | i+1,x => B*spend V T G B i x+paid V T G (i+1) x

theorem split (V : List α) (T : Schedule α) (G : Boundary α) (i : Nat) (x : α) :
    paid V T G i x+escape V T G i x = sum V (live V T G i x) := by
  rw [paid,escape,←sum_add]
  apply same_sum
  intro y _
  rw [safe]
  split <;> simp

theorem step (row : ∀ i, Row V (T i) B) (G : Boundary α) (i : Nat) (x : α) :
    sum V (live V T G (i+1) x)=B*escape V T G i x := by
  rw [live,sum_swap,escape,Nat.mul_comm,←sum_mul]
  apply same_sum
  intro z m
  rw [←mul_sum,row _ _ m]

theorem conserved (clean : Distinct V) (row : ∀ i, Row V (T i) B)
    (G : Boundary α) (i : Nat) (m : x∈V) :
    spend V T G B i x+escape V T G i x=B^i := by
  induction i with
  | zero => rw [spend,split,live,single clean m,Nat.pow_zero]
  | succ i ih =>
    rw [spend,Nat.add_assoc,split,step row,←Nat.mul_add,ih,Nat.pow_succ,Nat.mul_comm]

theorem safe_le (G : Boundary α) (i : Nat) (x y : α) (v : Nat) :
    safe G i x y v≤v := by
  rw [safe]
  split <;> omega

theorem ordered (small : ∀ i x y, G i x y → H i x y) (i : Nat) (x : α)
    (T : Schedule α) (V : List α) :
    ∀ y, safe H i x y (live V T H i x y) ≤ safe G i x y (live V T G i x y) := by
  induction i with
  | zero =>
    intro y
    rw [safe,safe,live,live]
    by_cases e : H 0 x y
    · rw [if_pos e]; exact Nat.zero_le _
    rw [if_neg e,if_neg (fun s => e (small _ _ _ s))]
    exact Nat.le_refl _
  | succ i ih =>
    intro y
    by_cases e : H (i+1) x y
    · rw [safe,if_pos e]; exact Nat.zero_le _
    rw [safe,safe,if_neg e,if_neg (fun s => e (small _ _ _ s)),live,live]
    exact sum_le (fun z _ => Nat.mul_le_mul_right _ (ih z))

theorem more_paid (clean : Distinct V) (row : ∀ i, Row V (T i) B)
    (small : ∀ i x y, G i x y → H i x y) (i : Nat) (m : x∈V) :
    spend V T G B i x ≤ spend V T H B i x := by
  have le : escape V T H i x ≤ escape V T G i x :=
    sum_le (fun y _ => ordered small i x T V y)
  have one := conserved (T:=T) clean row G i m
  have two := conserved (T:=T) clean row H i m
  omega

theorem live_small (V : List α) (T : Schedule α) (G : Boundary α) (x y : α) (i : Nat) :
    live V T G (i+1) x y ≤ sum V (fun z => live V T G i x z*T (i+1) z y) :=
  sum_le (fun _ _ => Nat.mul_le_mul_right _ (safe_le _ _ _ _ _))

theorem bill {c : Nat} (each : ∀ i, sum U (paid V T G i)*c≤U.length*B^i) (t : Nat) :
    sum U (spend V T G B t)*c≤(t+1)*(U.length*B^t) := by
  induction t with
  | zero => rw [Nat.one_mul]; exact each 0
  | succ i ih =>
    have e : sum U (spend V T G B (i+1))=
        B*sum U (spend V T G B i)+sum U (paid V T G (i+1)) := by
      rw [mul_sum,←sum_add]
      exact same_sum (fun _ _ => by rw [spend])
    rw [e,Nat.add_mul,Nat.mul_assoc B,Nat.succ_mul]
    apply Nat.add_le_add _ (each _)
    calc
      _ ≤ B*((i+1)*(U.length*B^i)) := Nat.mul_le_mul_left B ih
      _ = _ := by rw [Nat.pow_succ]; ac_rfl

#print axioms conserved
#print axioms more_paid
#print axioms bill

end
end Geo.Basin.Temp.Rise
