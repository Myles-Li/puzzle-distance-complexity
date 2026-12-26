-- SPDX-License-Identifier: MIT
import GeoTracking

/-! 把成对绕行迭代若干次，与随动槽位的理想交换逐点对齐。 -/
namespace Geo
set_option maxHeartbeats 950000
variable {a X Y u w t h base : Int} {q n j : Nat} {P : Int → Prop}
    {F : Nat → Int → Prop}

theorem pair_support (m : Margin q u w t) (good : Regular q P)
    (lo : h≤X) (hi : X<a+4) (l : h≤Y) (r : Y<a+4) (ne : X≠Y) :
    Support h (a+4) u h (a+4) u (pair X Y (a+4) u w P) := by
  have gap := good.place m
  cases m
  intro v
  by_cases far : ∀ d, P d → v.2<d-4 ∨ d+4<v.2
  · rw [pair_far hi r (by omega) gap v far]
    exact (plainPair_support hi (u:=u) (w:=w) (by omega)).relax
      lo (by omega) (by omega) lo (by omega) (by omega) v
  by_cases act : v.1=X ∨ v.1=Y
  · have range : 124*(q:Int)-4≤v.2 ∧ v.2≤148*(q:Int)+4 := by
      by_cases e : 124*(q:Int)-4≤v.2 ∧ v.2≤148*(q:Int)+4
      · exact e
      exfalso; apply far; intro d hd; have := good.2 _ hd; omega
    rw [pair_mid hi r ne good.1 v (by omega) (by omega) (by omega)]
    right
    simp only [exchange]
    repeat' first | omega | (split <;> try simp only)
  rw [pair_other hi r (by omega) gap v (by omega) (by omega)]
  exact (plainPair_support hi (u:=u) (w:=w) (by omega)).relax
    lo (by omega) (by omega) lo (by omega) (by omega) v

noncomputable def session (a X Y u w : Int) (F : Nat → Int → Prop) (j : Nat) :=
  passes (fun i => pair X Y (a+4) (u+2*i) (w-2*i) (F i)) j

def regularRun (a X u w : Int) (j : Nat) :=
  passes (fun i => plainPair X (a+4) (u+2*i) (w-2*i)) j

noncomputable def modelRun (X Y : Int) (F : Nat → Int → Prop) (j : Nat) :=
  passes (fun i => exchange X Y (F i)) j

structure Bound (n q : Nat) (a h X Y u w : Int) (F : Nat → Int → Prop) : Prop where
  top : 1≤a
  bottom : a+4≤n
  low : a≤h
  active : h≤X
  live : X<a+4
  partner : h≤Y
  inner : Y<a+4
  adj : X+1=Y ∨ Y+1=X
  left : 1≤u
  right : w≤n
  ok : ∀ i, Regular q (F i)

structure Part (n q : Nat) (a h X Y u w t : Int) (F : Nat → Int → Prop) (j : Nat) : Prop where
  motion : Sound n (X,u) (X,u+2*j) (session a X Y u w F j)
  frame : Support h (a+4) u h (a+4) u (session a X Y u w F j)
  keep : Compare a q u w t (u+2*j) (w-2*j) (t+2*j)
    (session a X Y u w F j) (modelRun X Y F j) (regularRun a X u w j)

theorem Bound.play (b : Bound n q a h X Y u w F) (j : Nat)
    (m : Margin q (u+2*j) (w-2*j) (t+2*j)) :
    Part n q a h X Y u w t F j := by
  induction j with
  | zero =>
    constructor
    · simp only [session,passes,Int.ofNat_zero,Int.mul_zero,Int.add_zero]
      exact @sound_unit n (X,u)
    · exact fun _ => .inl rfl
    · simp only [session,regularRun,modelRun,passes,Int.ofNat_zero,Int.mul_zero,
        Int.add_zero,Int.sub_zero]
      exact equal_compare a q u w t
  | succ j ih =>
    have before : Margin q (u+2*j) (w-2*j) (t+2*j) := by
      cases m; constructor <;> omega
    obtain ⟨pa,su,eq⟩ := ih before
    obtain ⟨top,bot,low,act,live,partner,inner,adj,l,r,g⟩ := b
    have m0 := (g j).place before
    have ne : X≠Y := by omega
    have sup := pair_support before (g j) act live partner inner ne
    have cmp := compare_pair before (g j) (a:=a) (by omega) live (by omega) inner ne
    have up : u+2*(↑(j+1):Int)=u+2*j+2 := by omega
    have dn : w-2*(↑(j+1):Int)=w-2*j-2 := by omega
    have late : t+2*(↑(j+1):Int)=t+2*j+2 := by omega
    cases before
    constructor
    · rw [up]
      exact pa.join (b:=(X,u+2*j))
        (sound_pair (by omega) (by omega) bot live inner adj (by omega) (by omega)
          (by omega) (g j).1 m0)
    · exact su.join (sup.relax (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega))
    rw [up,dn,late]
    exact eq.join cmp

end Geo
