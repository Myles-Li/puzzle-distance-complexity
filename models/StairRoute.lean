-- SPDX-License-Identifier: MIT
-- 真实轨迹。列表不含起格，逐步记录空格目的地，含最后一步。
import StairBase
open ClearRows Parking OptimalSearch Belt.Reversed MDPad
open OptimalSearch.Sliding.Hard (Filled advance)
namespace MDStair
variable {N : Nat} {A B C : Normal N} {u v : List Pos}

inductive Track {N : Nat} : Normal N → List Pos → Normal N → Prop
  | nil (A) : Track A [] A
  | cons {A B C w} (e : RealEdge N A B) (p : Track B w C) : Track A (B.2::w) C

theorem Track.walk (p : Track A u B) : Walk (RealEdge N) A u.length B := by
  induction p with
  | nil => exact .root
  | cons e _ ih => exact Walk.cons e ih

theorem Track.join (a : Track A u B) (b : Track B v C) : Track A (u++v) C := by
  induction a with
  | nil => exact b
  | cons e _ ih => exact .cons e (ih b)

theorem Track.full (a : Track A u B) (ok : Filled N A) : Filled N B := by
  induction a with
  | nil => exact ok
  | cons e _ ih => exact ih (advance ok e)

theorem track_walk {k : Nat} (p : Walk (RealEdge N) A k B) :
    ∃ w, Track A w B ∧ w.length=k := by
  induction p with
  | root => exact ⟨_,.nil _,rfl⟩
  | snoc _ e ih =>
    obtain ⟨w,t,rfl⟩ := ih
    exact ⟨_,t.join (.cons e (.nil _)),by simp⟩

theorem Track.cut {x : Pos} (p : Track A u C) (m : x∈u) :
    ∃ a b B, u=a++b ∧ Track A a B ∧ B.2=x ∧ Track B b C := by
  induction p with
  | nil => contradiction
  | @cons A B C w e rest ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨[B.2],w,B,rfl,.cons e (.nil _),rfl,rest⟩
    obtain ⟨a,b,D,rfl,left,h,right⟩ := ih m
    exact ⟨B.2::a,b,D,rfl,.cons e left,h,right⟩

#print axioms Track.cut
end MDStair
