/- SPDX-License-Identifier: MIT
   将统一钱包接到共同预算最小值，分别覆盖两轴的全盘额外界。-/
import UniformProjection
import PatternCost

open ClearRows OptimalSearch
namespace Parking
set_option maxHeartbeats 1200000
variable {T : Type} [DecidableEq T]

abbrev View (P : List T) := Box (Sub P)
def mdV (x y : Box T) : T → Nat := fun i => ((x.1 i).1-(y.1 i).1).natAbs
def mdH (x y : Box T) := budgetH x y
def gap1 (k a b : Int) : Nat :=
  if k<a ∧ k<b then (if a≤b then (a-k).natAbs else (b-k).natAbs)
  else if a<k ∧ b<k then (if a≤b then (b-k).natAbs else (a-k).natAbs) else 0
def detour (k : Int) (x y : Box T) : Cost T :=
  fun i => gap1 k (x.1 i).1 (y.1 i).1

theorem via_center (k : Int) (x y : Box T) (all : List T) :
    total (all.map (baseV k x y)) =
      total (all.map (mdV x y)) + 2*total (all.map (detour k x y)) := by
  have single (i : T) : baseV k x y i = mdV x y i+2*detour k x y i := by
    unfold baseV mdV detour gap1
    split <;> split <;> first | omega | split <;> omega
  induction all with
  | nil => rfl
  | cons i tail ih =>
    rw [List.map_cons,List.map_cons,List.map_cons,total,total,total,single,ih]; omega

theorem joint_bound (n b : Nat) (k : Int) (x y : Box T)
    (left : Proper n x.1 x.2) (right : Proper n y.1 y.2)
    (all : List T) (distinct : Distinct all) (full : ∀ i, i∈all)
    (size : all.length+1=n*n)
    (scale : 1≤b ∧ 65536*(b:Int)≤n ∧ 2*k=n)
    (long : ∀ i, (n:Int) ≤ 32*(budgetH x y i:Int))
    (J : Bool → Box T → Nat) (factor : Nat)
    (JV : J true x ≤ factor*total (all.map (mdV x y)))
    (JH : J false x ≤ factor*total (all.map (mdH x y))) :
    (joint (Y:=View) project (rule n) b J factor x y:Int) ≤
       total (all.map (mdV x y)) + (total (all.map (mdH x y)):Int)
       +2*(total (all.map (detour k x y)):Int)+580*(n:Int)*(b:Int)+4*(b:Int) := by
  obtain ⟨len,sol⟩ := uniform_projection n b k x y left right all distinct full size scale long
  have supports : Covers (Y:=View) project (rule n) b x y (purse n b k x y all) :=
    fun P l _ => sol P l
  have ok : AxisOK J factor x (purse n b k x y all) := by
    intro axis
    unfold purse
    rw [axis_cash]
    cases axis
    · exact JH
    · exact Nat.le_trans JV (Nat.mul_le_mul_left _
        (total_mono (mdV x y) (budgetV n k b x y) all (fun i _ => dominates_V n b k x y i)))
  have short := joint_le supports ok
  rw [via_center] at len
  unfold mdH
  omega

theorem supports_changes {E : Box T → Box T → Prop} (n : Nat) (J : Bool → Box T → Nat)
    (factor : Nat) (sub : ∀ x y, E x y → RealEdge n x y)
    (change : ∀ x y, E x y → ∀ v, J v x ≤ factor*(if vertical x.2 y.2=v then 1 else 0)+J v y) :
    Supports (Y:=View) E project (rule n) J factor := by
  intro x y e
  obtain ⟨a,step⟩ := simulate n x y (sub x y e)
  have align : a.2=vertical x.2 y.2 := (step []).2.2.2.2.1
  exact ⟨a,step,by rw [align]; exact change x y e⟩

#print axioms joint_bound
#print axioms supports_changes
end Parking
