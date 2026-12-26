-- SPDX-License-Identifier: MIT
import GeoBack
/-!
单带内区和两端转弯的合成。第一次从 (B,4) 开始，第二次从 A 的上方垂直进入。
-/
namespace Geo
set_option maxHeartbeats 1000000
variable {n q : Nat} {a : Int}

def hinge (q : Nat) : Int := 4+8*(q:Int)
def door (q : Nat) : Int := 9+48*(q:Int)

theorem forward_piece (fit : Fit n q a) :
    ∃ b : Flow, ∀ p : Perm q, ∃ f : Flow,
      Sound n (a+1,4) (a+1,hinge q) f ∧
      Support (a+1) (a+4) 4 (a+1) (a+4) 4 f ∧
      Compare a q 4 ((n:Int)-1) 0 (hinge q) ((n:Int)-1-8*(q:Int)) (8*(q:Int))
        f (stageOne a p) b := by
  refine ⟨regularRun a (a+1) 4 ((n:Int)-1) (4*q),?_⟩
  intro p
  cases fit
  have b : Bound n q a (a+1) (a+1) (a+2) 4 ((n:Int)-1) (marks q p (140*(q:Int))) :=
    ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
      by omega,by omega,fun i => marks_regular p i (by omega) (by omega)⟩
  obtain ⟨path,sup,keep⟩ := b.play (t:=0) (4*q) (by constructor <;> omega)
  rw [show 4+2*(↑(4*q):Int)=hinge q by unfold hinge; omega] at path keep
  rw [show (n:Int)-1-2*(↑(4*q):Int)=n-1-8*(q:Int) by omega,
    show 0+2*(↑(4*q):Int)=8*(q:Int) by omega] at keep
  exact ⟨_,path,sup,keep⟩

theorem return_piece (fit : Fit n q a) :
    ∃ b : Flow, ∀ p : Perm q, ∃ g : Flow,
      Sound n (a-1,hinge q+1) (a+5,door q) g ∧
      Support (a-1) (a+5) (hinge q) (a-1) (a+4) (hinge q+1) g ∧
      Quiet a (a+5) (door q) g ∧
      Compare a q (hinge q) ((n:Int)-1-8*(q:Int)) (8*(q:Int))
        (door q) ((n:Int)-1-48*(q:Int)) (48*(q:Int)) g (stageTwo a p) b := by
  obtain ⟨b,body⟩ := back_body fit
  let e := drop (a-1) (a+1) (hinge q)
  refine ⟨compose e b,?_⟩
  intro p
  obtain ⟨g,path,sup,quiet,k⟩ := body p
  have coord : 5+8*(q:Int)=hinge q+1 := by unfold hinge; omega
  rw [coord] at path k
  cases fit
  have _h : hinge q=4+8*(q:Int) := rfl
  have cmp := compare_drop (X:=a-1) (Y:=a+1) (a:=a) (q:=q) (u:=hinge q)
    (w:=(n:Int)-1-8*(q:Int)) (t:=8*(q:Int)) (by constructor <;> omega)
  have full := cmp.join k
  rw [unit_compose] at full
  have first : Sound n (a-1,hinge q+1) (a+1,hinge q+1) e :=
    sound_drop (by omega) (by omega) (by omega) (by omega)
  have frame : Support (a-1) (a+5) (hinge q) (a-1) (a+4) (hinge q+1) e := by
    rw [show a+5=a+4+1 by omega]
    exact drop_support (a:=a-1) (b:=a+4) (u:=hinge q) (X:=a-1) (Y:=a+1) (by omega) (by omega) (by omega) (by omega)
  refine ⟨_,first.join path,frame.join sup,?_,full⟩
  intro v off
  have off' : e v=⟨v,0⟩ := by
    simp only [e,drop]
    rw [line_down (by omega),if_neg (by omega)]
  simp only [compose,off',quiet v off,Nat.zero_add]

def Corridor (n q : Nat) (a : Int) :=
  ∃ out : Flow, ∀ p : Perm q, ∃ f g : Flow,
    Sound n (a+1,4) (a+1,hinge q) f ∧
    Sound n (a-1,hinge q+1) (a+5,door q) g ∧
    Support (a+1) (a+4) 4 (a+1) (a+4) 4 f ∧
    Support (a-1) (a+5) (hinge q) (a-1) (a+4) (hinge q+1) g ∧
      Quiet a (a+5) (door q) g ∧
    (∀ v, compose f g v=out v) ∧ (∀ v,(out v).cost=md v (out v).pos) ∧
    (∀ i : Fin q, (f (a+1,144*(q:Int)+1+4*(i.val:Int))).pos=
      (a+2,140*(q:Int)+4*((p.to i).val:Int)))

open Classical
theorem corridor (fit : Fit n q a) : Corridor n q a := by
  obtain ⟨b,left⟩ := forward_piece fit
  obtain ⟨c,right⟩ := return_piece fit
  let id₀ : Perm q := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
  let out : Flow := fun x =>
    if Central a q 0 x then compose (stageOne a id₀) (stageTwo a id₀) x else compose b c x
  have zero (v : XY) : Live (a+4) 4 ((n:Int)-1) 0 v v := by
    intro _ _
    exact ⟨rfl,fun _ => Int.le_refl _,fun _ => ⟨Int.le_refl _,by omega⟩⟩
  refine ⟨out,?_⟩
  intro p
  obtain ⟨f,f₁,f₂,k⟩ := left p
  obtain ⟨g,g₁,g₂,g₃,l⟩ := right p
  have cmp := k.join l
  refine ⟨f,g,f₁,g₁,f₂,g₂,g₃,?_,?_,?_⟩
  · intro v
    by_cases h : Central a q 0 v
    · rw [show out v=_ from if_pos h,(cmp.middle v h).1]
      exact circuit_eq a p id₀ v
    rw [show out v=_ from if_neg h]
    exact cmp.edge v v h (zero v)
  · intro v
    by_cases h : Central a q 0 v
    · rw [show out v=_ from if_pos h]; exact circuit_md a id₀ v
    rw [show out v=_ from if_neg h]
    have e := (cmp.update v v (zero v)).1
    have self : md v v=0 := by simp [md]
    rw [self,Nat.zero_add] at e
    exact e.symm
  intro i
  have two := fit.two
  have small := i.isLt
  rw [(k.middle _ (by simp only [Central]; omega)).1]
  exact read_slot a p i

#print axioms corridor
end Geo
