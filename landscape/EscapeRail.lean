/-
SPDX-License-Identifier: MIT
载牌所在的直线旁取一条平行线。空格在平行线上接近每段换位的起点，
返程时可原样撤销接近路径。若原直线穿过右下角，离开右下角时先走垂直的一步。
-/
import EscapeLocal
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin.Exit
set_option maxHeartbeats 1350000
variable {n k l r : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}

variable {axis : Bool} {f : XY → XY}

def offset (n : Nat) (u : Int) := if u=(n:Int) then u-1 else u+1
def neighbor (n : Nat) (axis : Bool) (a : XY) : XY :=
  if axis then (offset n a.1,a.2) else (a.1,offset n a.2)
def gate (n : Nat) (axis : Bool) (a : XY) : XY :=
  if axis then (offset n a.1,(n:Int)) else ((n:Int),offset n a.2)

theorem neighbor_ok (axis : Bool) (size : 5≤n) (ha : InBoard n a) :
    InBoard n (neighbor n axis a) ∧ InBoard n (gate n axis a) ∧
    md (neighbor n axis a) a=1 ∧ side axis (neighbor n axis a)≠ side axis a := by
  cases axis <;> simp [neighbor,gate,offset,side,md,InBoard] at * <;> split <;> omega

theorem parallel (n : Nat) (same : side axis a=side axis b) :
    side axis (neighbor n axis a)=side axis (neighbor n axis b) ∧
    md (neighbor n axis a) (neighbor n axis b)=md a b := by
  cases axis <;> simp [neighbor,side,md] at * <;> rw [same] <;> simp

theorem parallel_safe (same : side axis a=side axis b)
    (cost : md a c+md c b=md a b) : side axis c=side axis a := by
  cases axis <;> simp [side,md] at * <;> omega

theorem gate_safe (n : Nat) (axis : Bool) (ha : InBoard n a)
    (cost : md ((n:Int),(n:Int)) c+md c (gate n axis a)=
      md ((n:Int),(n:Int)) (gate n axis a)) :
    side axis c≠side axis a ∨ c=((n:Int),(n:Int)) := by
  by_cases e : side axis c=side axis a
  · right
    apply Prod.ext <;> cases axis <;> simp [side,md,gate,offset,InBoard] at * <;>
      split at cost <;> omega
  exact .inl e

theorem approach (axis : Bool) (size : 5≤n) (ok : Filled n x) (blank : x.2=((n:Int),(n:Int)))
    (ha : InBoard n a) :
    ∃ y k, y.2=neighbor n axis a ∧ k≤4*n ∧
      Along n (fun c => side axis c≠side axis a ∨ c=x.2) x k y := by
  obtain ⟨target,entry,_,safe⟩ := neighbor_ok axis size ha
  let P := fun c => side axis c≠side axis a ∨ c=x.2
  have first (v : XY) (h : md x.2 v+md v (gate n axis a)=md x.2 (gate n axis a)) : P v := by
    dsimp only [P]
    rw [blank] at h ⊢
    exact gate_safe n axis ha h
  obtain ⟨u,atGate,toGate⟩ := travel ok entry first
  have same : side axis u.2=side axis (neighbor n axis a) := by
    rw [atGate]
    cases axis <;> rfl
  have last (v : XY) (h : md u.2 v+md v (neighbor n axis a)=md u.2 (neighbor n axis a)) :
      P v := Or.inl (by rw [parallel_safe same h,same]; exact safe)
  have next := walk_full ok toGate.path
  obtain ⟨y,atRail,toRail⟩ := travel next target last
  have left := md_bound ok.1.blank entry
  have right := md_bound next.1.blank target
  exact ⟨y,_,atRail,by omega,toGate.join toRail⟩

#print axioms approach
end Geo.Basin.Exit
