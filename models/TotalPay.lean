/- SPDX-License-Identifier: MIT
   上下两端共用钱包实长。按初始坐标计提，预算与 P 无关。-/
import BoxBound
open ClearRows OptimalSearch
namespace Parking
set_option maxHeartbeats 1800000
variable {T : Type} {n : Int} {s t u : Board T} {z w y : Pos}
variable {v v' h h' : Cost T} {a b : Nat}

theorem fixed_charge (xs : List T) (f : T → Bool) (g : T → Nat) (m : Nat)
    (exactly : ∀ i, g i=(if f i then m else 0)) :
    total (xs.map g)=m*(xs.filter f).length := by
  induction xs with
  | nil => simp [total]
  | cons i xs ih =>
    rw [List.map_cons,total,exactly,ih]
    cases e : f i <;> simp [List.filter,e,Nat.mul_add,Nat.add_comm]

theorem launch_total (ok : Proper n s z) (all : List T) (dist : Distinct all) (b : Nat) :
    total (all.map (fun i => launchPay n b z (s i))) ≤ b := by
  let f (i : T) := decide ((s i).2=z.2 ∧ (if up n b z then
    z.1-b≤(s i).1 ∧ (s i).1<z.1 else z.1<(s i).1 ∧ (s i).1≤z.1+b))
  rw [fixed_charge all f _ 1 (by intro i; simp [f,launchPay]),Nat.one_mul]
  let start := if up n b z then z.1-b else z.1+1
  have bound := bound_rect (o:=(start,z.2)) (height:=b) (width:=1)
    (by omega) (by omega) ok all dist f (by
      intro i e
      simp only [f,decide_eq_true_eq] at e
      dsimp [rectangle,start]
      cases hi : up n b z <;> simp [hi] at e ⊢ <;> omega)
  rw [Int.mul_one] at bound; omega

theorem band_total (ok : Proper n s z) (all : List T) (dist : Distinct all) (b : Nat)
    (pos : 1≤b) (k : Int) :
    (total (all.map (fun i => bandPay k b (s i))):Int) ≤ 290*n*(b:Int) := by
  let f (i : T) := decide (k-24*(b:Int)≤(s i).1 ∧ (s i).1≤k+4*(b:Int))
  rw [fixed_charge all f _ 10 (by intro i; simp [f,bandPay])]
  have nonneg : 0≤n := by have := ok.blank; unfold InBoard at this; omega
  have bound := bound_rect (o:=(k-24*(b:Int),1)) (height:=29*(b:Int)) (width:=n)
    (by omega) nonneg ok all dist f (by
      intro i e
      have range := ok.labeled i
      simp [f] at e; unfold InBoard at range; dsimp [rectangle]; omega)
  rw [Int.mul_comm _ n,←Int.mul_assoc,Int.mul_comm n 29,Int.mul_assoc] at bound
  rw [Int.mul_assoc,Int.ofNat_mul]
  omega

def baseV (k : Int) (x y : Box T) : Cost T :=
  fun i => ((x.1 i).1-k).natAbs+((y.1 i).1-k).natAbs

theorem sum_v (n k : Int) (b : Nat) (x y : Box T) (all : List T) :
    total (all.map (budgetV n k b x y)) =
      total (all.map (baseV k x y)) +
      2*total (all.map (fun i => launchPay n b x.2 (x.1 i)))+
      2*total (all.map (fun i => launchPay n b y.2 (y.1 i)))+
      total (all.map (fun i => bandPay k b (x.1 i)))+
      total (all.map (fun i => bandPay k b (y.1 i))) := by
  induction all with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.map_cons,total,ih]
    unfold budgetV baseV sideV
    omega

theorem total_upper (n k : Int) (b : Nat) (x y : Box T) (all : List T)
    (left : Proper n x.1 x.2) (right : Proper n y.1 y.2)
    (dist : Distinct all) (pos : 1≤b) :
    ((cash (budgetV n k b x y) (budgetH x y) all).length:Int) ≤
      total (all.map (baseV k x y)) + (total (all.map (budgetH x y)):Int)
      + 580*n*(b:Int)+4*(b:Int) := by
  rw [length_cash,sum_v]
  have la := launch_total left all dist b
  have lb := launch_total right all dist b
  have ba := band_total left all dist b pos k
  have bb := band_total right all dist b pos k
  rw [Int.mul_assoc] at ba bb ⊢
  omega

#print axioms total_upper
end Parking
