-- SPDX-License-Identifier: MIT
-- 有效交换脚本到带有全部几何逻辑地址的真实 Plan。计数与每层坐标标号同步。
import RibbonRoll
namespace Weave
open Ribbon RibbonLayout Bosboom ArcNet
variable {X C : Type} {j : Job X C} {t c i n m : Nat} {s : Script} {w : List (Band C)}

theorem separate {T : Type} {l r p q : List T} {x y : T}
    (eq : l ++ x::r = p ++ y::q) (len : l.length = p.length) :
    l=p ∧ x=y ∧ r=q := by
  induction l generalizing p with
  | nil =>
    cases p with
    | nil => exact ⟨rfl,(List.cons.inj eq).1,(List.cons.inj eq).2⟩
    | cons => contradiction
  | cons a l ih =>
    cases p with
    | nil => contradiction
    | cons b p =>
      change a :: (l ++ x::r) = b :: (p ++ y::q) at eq
      obtain ⟨rfl,xh,yh⟩ := ih (List.cons.inj eq).2 (Nat.succ.inj len)
      exact ⟨congrArg (fun t => t::l) (List.cons.inj eq).1,xh,yh⟩

theorem sweep_nil (h : Sweep (Connected j.u j.cs) i .done w) : w = [] := by
  cases h; rfl

theorem pieces (h : Sweep (Connected j.u j.cs) i (.place n m s) w) :
    ∃ (l r : List (Band C)) (v : Band C), w = l ++ v::r ∧
      n = l.length ∧ m = r.length ∧
      Roll (Connected j.u j.cs) i (.cap v.1) v.2 r ∧
      Sweep (Connected j.u j.cs) (i+r.length) s (l ++ lower i r) := by
  cases h with
  | @place i s l u z r h g => exact ⟨l,r,(u,z),rfl,rfl,rfl,h,g⟩

theorem width (h : Sweep (Connected j.u j.cs) i (.place n m s) w) :
    w.length = n+m+1 := by
  obtain ⟨l,r,v,e,a,b,_⟩ := pieces h
  rw [e,a,b,List.length_append,List.length_cons]
  omega

theorem divide_sweep (h : Sweep (Connected j.u j.cs) i (.place n m s) w)
    (cut : Stage.Split w n m) :
    Roll (Connected j.u j.cs) i (.cap cut.pivot.1) cut.pivot.2 cut.right ∧
    Sweep (Connected j.u j.cs) (i+cut.right.length) s (cut.left ++ lower i cut.right) := by
  obtain ⟨l,r,v,e,a,b,h₁,h₂⟩ := pieces h
  obtain ⟨rfl,rfl,rfl⟩ := separate (cut.exact.symm.trans e) (cut.lsize.trans a)
  exact ⟨h₁,h₂⟩

def run {i t c : Nat} {w : List (Band C)} (s : Script)
    (h : Sweep (Connected j.u j.cs) i s w) (b : Closed j w t c) :
    Closed j [] (t + s.lines + 4*s.boxes) (c+s.boxes) :=
  match s with
  | .done => b.resize (sweep_nil h) rfl rfl
  | .place n m s => by
    let a := Stage.sectionAt w n m (width h)
    have x := divide_sweep h a
    let q := runPhase a.left a.right x.1 (b.resize a.exact rfl rfl)
    let y := run s x.2 q
    exact y.resize rfl
      (by rw [a.rsize,Script.lines,Script.boxes]; omega)
      (by rw [a.rsize,Script.boxes]; omega)
end Weave
#print axioms Weave.run

