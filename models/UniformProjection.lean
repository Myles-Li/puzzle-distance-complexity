/- SPDX-License-Identifier: MIT
   线性规模的全部局部图案，公用一套逐牌逐轴整数预算。
   直接从两端的坐标出发生成带标签的单格滑步路径存在性证据。-/
import SparePay
open ClearRows OptimalSearch
namespace Parking

variable {T : Type} [DecidableEq T]

def purse (n b : Nat) (k : Int) (x y : Box T) (all : List T) : List (Full T) :=
  cash (budgetV n k b x y) (budgetH x y) all

theorem uniform_projection (n b : Nat) (k : Int) (x y : Box T)
    (left : Proper n x.1 x.2) (right : Proper n y.1 y.2)
    (all : List T) (distinct : Distinct all) (full : ∀ i, i∈all)
    (size : all.length+1=n*n)
    (scale : 1≤b ∧ 65536*(b:Int)≤n ∧ 2*k=n)
    (long : ∀ i, (n:Int) ≤ 32*(budgetH x y i:Int)) :
    ((purse n b k x y all).length:Int) ≤
      total (all.map (baseV k x y)) + (total (all.map (budgetH x y)):Int)
      + 580*(n:Int)*(b:Int)+4*(b:Int) ∧
    ∀ P : List T, P.length≤b →
      ∃ l, Charged (rule n P) (project P x) l (project P y) ∧
        Fits P (purse n b k x y all) l :=
  ⟨total_upper n k b x y all left right distinct scale.1,
   joint_cash n b k x y left right all distinct full scale long
     (spare_axis left distinct size ⟨scale.1,scale.2.1⟩ long)⟩

theorem dominates_V (n b : Nat) (k : Int) (x y : Box T) (i : T) :
    ((x.1 i).1-(y.1 i).1).natAbs ≤ budgetV n k b x y i := by
  unfold budgetV sideV
  omega

#print axioms simulate
#print axioms uniform_projection
#print axioms dominates_V
end Parking
