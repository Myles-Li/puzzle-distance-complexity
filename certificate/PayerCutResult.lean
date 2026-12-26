-- SPDX-License-Identifier: MIT
-- 一块盘分开两类模式表。仅按牌和轴定价时，二次宽模式仍漏掉两步。
-- 若收费还能读取本次滑步有无跨过区域边界，则只用固定的单牌表即可恢复全部差额。
import PayerCutGeo
import PayerCutExact
open ClearRows Parking OptimalSearch OptimalSearch.Sliding Belt.Reversed
namespace Geo.Cut
open Comb Nest Axis

def wall (n : Nat) : Mask :=
  paint n ((n-8)/4) ((n-(1+8*(n/256)))/8-1)

theorem divide {n : Nat} (big : 512≤n) :
    let q := n/256
    ∃ (S : Normal n) (p : Number n),
      (rowGoal n).1 p=corner n 0 0 ∧
      Family n (capacity n q) (multiplicity q) (depth q) S ∧
      Panels n q (slots n q) (capacity n q) S ∧
      Sharp n (wall n) p S ∧
      ∀ b r,b<slots n q → r<capacity n q →
        jointAll n b r S=score n S ∧
        ∀ L, 0<L → ∀ H,Checkable n b r L H →
          Forced n (multiplicity q) L (score n S+2) S H := by
  have two : 2≤n/256 := by omega
  have fit : 256*(n/256)≤n := by omega
  obtain ⟨S,data,h,room,r,l,f,seal,rfl⟩ := build_large two fit
  obtain ⟨p,home,good⟩ := located room r l seal
  exact ⟨_,p,home,data,h, sharp good data.2.1.1,fun b c small narrow =>
    ⟨joint_equal (h.start small narrow),fun _ pos _ ok => h.force small narrow pos ok⟩⟩

theorem distinguish {n : Nat} (big : 512≤n) :
    ∃ (S : Normal n) (p : Number n),
      Exact (RealEdge n) S (rowGoal n) (score n S+2) ∧ Sharp n (wall n) p S ∧
      ∀ b, 35*b<n*n →
        jointAll n b b S=score n S ∧
        Forced n (multiplicity (n/256)) 1 (score n S+2) S (jointAll n b b) := by
  have two : 2≤n/256 := by omega
  have fit : 256*(n/256)≤n := by omega
  obtain ⟨low,cmp⟩ := Comb.supply two fit
  obtain ⟨S,p,_,data,_,strong,details⟩ := divide big
  refine ⟨S,p,data.2.1,strong,?_⟩
  intro b small
  obtain ⟨weak,forced⟩ := details b b (by omega) (by omega)
  exact ⟨weak,forced 1 (by decide) _ (joint_check n b b)⟩

#print axioms divide
#print axioms distinguish
end Geo.Cut
