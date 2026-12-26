/-
SPDX-License-Identifier: MIT
未选入任何槽的数字块随本行做平移，不会中途卷入交换。
-/
import GeoMarked
namespace Geo
set_option maxHeartbeats 1300000
variable {q : Nat} {b a e z : Int}

theorem clear_move {b' z' : Int} (miss : ¬marked q b z) (same : z'-b'=z-b) :
    ¬marked q b' z' := by
  rintro ⟨i,u,bu,eq⟩
  unfold slot at eq
  exact miss ⟨i,u,bu,by unfold slot; omega⟩

theorem x_clear (X Y b z : Int) (p : Perm q) (miss : ¬marked q (originX b q) z) :
    stage X Y b p (4*q) (X,z) = ⟨(X,z-8*(q:Int)),8*q⟩ := by
  rw [x_free X Y p miss]
  simp only [Token.mk.injEq,Prod.mk.injEq,true_and]
  exact ⟨by omega,by omega⟩

theorem freeA (a : Int) (p : Perm q) (miss : ¬marked q (132*(q:Int)) z) :
    circuit a p (a,z)=⟨(a,z),0⟩ := by
  have h1 := stage_off (q:=q) (show a≠a+1 by omega) (show a≠a+2 by omega)
  have h2 := y_free (show a+1≠a by omega) p miss (4*q)
  have h3 := stage_off (q:=q) (show a≠a+3 by omega) (show a≠a+2 by omega)
  have h4 := plain_off (show a≠a+2 by omega)
  simp only [circuit,stageOne,stageTwo,compose,h1,h2,h3,h4,Nat.add_zero]

theorem freeB (a : Int) (p : Perm q) (miss : ¬marked q (144*(q:Int)+1) z) :
    circuit a p (a+1,z)=⟨(a+1,z-24*(q:Int)),24*q⟩ := by
  have h1 := x_clear (a+1) (a+2) (140*(q:Int)) z p (clear_move miss (by unfold originX; omega))
  have h2 := x_clear (a+1) a (132*(q:Int)) (z-8*(q:Int)) p
    (clear_move miss (by unfold originX; omega))
  have h3 := stage_off (q:=q) (show a+1≠a+3 by omega) (show a+1≠a+2 by omega)
  have h4 := plain_off (show a+1≠a+2 by omega)
  have h5 := x_clear (a+1) (a+2) (124*(q:Int)) (z-8*(q:Int)-8*(q:Int)) p
    (clear_move miss (by unfold originX; omega))
  simp only [circuit,stageOne,stageTwo,compose,h1,h2,h3,h4,h5,
    Token.mk.injEq,Prod.mk.injEq,true_and]
  exact ⟨by omega,by omega⟩


theorem freeC (a : Int) (p : Perm q) (miss : ¬marked q (140*(q:Int)) z) :
    circuit a p (a+2,z)=⟨(a+2,z-16*(q:Int)),16*q⟩ := by
  have h1 := y_free (show a+1≠a+2 by omega) p miss (4*q)
  have h2 := stage_off (q:=q) (show a+2≠a+1 by omega) (show a+2≠a by omega)
  have h3 := y_free (show a+3≠a+2 by omega) p miss (4*q)
  have h4 : plain (a+2) (a+1) (8*q) (a+2,z) = ⟨(a+2,z-16*(q:Int)),16*q⟩ := by
    rw [plain_x]
    simp only [Token.mk.injEq,Prod.mk.injEq,true_and]
    exact ⟨by omega,by omega⟩
  have free : ¬marked q (124*(q:Int)) (z-16*(q:Int)) := clear_move miss (by omega)
  have h5 := y_free (show a+1≠a+2 by omega) p free (4*q)
  simp only [circuit,stageOne,stageTwo,compose,h1,h2,h3,h4,h5,Nat.add_zero,Nat.zero_add]

theorem freeD (a : Int) (p : Perm q) (miss : ¬marked q (144*(q:Int)+1) z) :
    circuit a p (a+3,z)=⟨(a+3,z-8*(q:Int)),8*q⟩ := by
  have h1 := stage_off (q:=q) (show a+3≠a+1 by omega) (show a+3≠a+2 by omega)
  have h2 := stage_off (q:=q) (show a+3≠a+1 by omega) (show a+3≠a by omega)
  have h3 := x_clear (a+3) (a+2) (140*(q:Int)) z p (clear_move miss (by unfold originX; omega))
  have h4 := plain_off (show a+3≠a+2 by omega)
  simp only [circuit,stageOne,stageTwo,compose,h1,h2,h3,h4,Nat.add_zero,Nat.zero_add]

theorem outer (a : Int) (p : Perm q) (z : Int)
    (A : e≠a) (B : e≠a+1) (C : e≠a+2) (D : e≠a+3) :
    circuit a p (e,z)=⟨(e,z),0⟩ := by
  simp only [circuit,stageOne,stageTwo,compose,stage_off B C,stage_off B A,stage_off D C,
    plain_off C,Nat.add_zero]

end Geo
