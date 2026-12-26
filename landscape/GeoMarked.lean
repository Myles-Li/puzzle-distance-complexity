/-
SPDX-License-Identifier: MIT
四次交换，一段追平。对 π(i)=j 的四个初始槽逐一追踪。
终点只依赖输入槽，费用恰等于净横移加两次同向竖移。
-/
import GeoStage
namespace Geo
set_option maxHeartbeats 1400000
variable {q : Nat} {a b e X Y : Int}

noncomputable def circuit (a : Int) (p : Perm q) := compose (stageOne a p) (stageTwo a p)

theorem from_x (ne : X≠Y) (b fromCol : Int) (p : Perm q) (i : Fin q) (be : bit e)
    (col : fromCol=originX b q) :
    stage X Y b p (4*q) (X,slot fromCol i e) =
      ⟨(Y,slot b (p.to i) e),2*(tick p i+1)⟩ := by
  rw [col]
  exact x_slot ne b p i be

theorem from_y (ne : X≠Y) (b toCol : Int) (p : Perm q) (i : Fin q) (be : bit e)
    (col : toCol=originX b q-8*(q:Int)) :
    stage X Y b p (4*q) (Y,slot b (p.to i) e) =
      ⟨(X,slot toCol i e),2*(4*q-tick p i)⟩ := by
  rw [col]
  exact y_slot ne b p i be

theorem read_slot (a : Int) (p : Perm q) (i : Fin q) :
    (stageOne a p (a+1,144*(q:Int)+1+4*(i.val:Int))).pos =
      (a+2,140*(q:Int)+4*((p.to i).val:Int)) := by
  have step := from_x (show a+1≠a+2 by omega) (140*(q:Int)) (144*(q:Int)+1) p i
    (show bit 0 from Or.inl rfl) (by unfold originX; omega)
  simp only [slot,Int.add_zero] at step
  rw [stageOne,step]

theorem markedB (a : Int) (p : Perm q) (i : Fin q) (be : bit e) :
    circuit a p (a+1,slot (144*(q:Int)+1) i e) =
      ⟨(a+3,slot (136*(q:Int)+1) i e),8*q+2⟩ := by
  have h1 := from_x (show a+1≠a+2 by omega) (140*(q:Int)) (144*(q:Int)+1) p i be
    (by unfold originX; omega)
  have h2 := stage_off (q:=q) (show a+2≠a+1 by omega) (show a+2≠a by omega)
  have h3 := from_y (show a+3≠a+2 by omega) (140*(q:Int)) (136*(q:Int)+1) p i be
    (by unfold originX; omega)
  have h4 := plain_off (show a+3≠a+2 by omega)
  have h5 := stage_off (q:=q) (show a+3≠a+1 by omega) (show a+3≠a+2 by omega)
  have bound := tick_bound p i
  simp only [circuit,stageOne,stageTwo,compose,h1,h2,h3,h4,h5,Token.mk.injEq,true_and]
  omega


theorem markedA (a : Int) (p : Perm q) (j : Fin q) (be : bit e) :
    circuit a p (a,slot (132*(q:Int)) j e) =
      ⟨(a+2,slot (124*(q:Int)) j e),8*q+2⟩ := by
  let i := p.back j
  have pi : p.to i=j := p.right j
  have h1 := stage_off (q:=q) (show a≠a+1 by omega) (show a≠a+2 by omega)
  have h2 := from_y (show a+1≠a by omega) (132*(q:Int)) (128*(q:Int)+1) p i be
    (by unfold originX; omega)
  have h3 := stage_off (q:=q) (show a+1≠a+3 by omega) (show a+1≠a+2 by omega)
  have h4 := plain_off (show a+1≠a+2 by omega)
  have h5 := from_x (show a+1≠a+2 by omega) (124*(q:Int)) (128*(q:Int)+1) p i be
    (by unfold originX; omega)
  rw [pi] at h2 h5
  have bound := tick_bound p i
  simp only [circuit,stageOne,stageTwo,compose,h1,h2,h3,h4,h5,Token.mk.injEq,true_and]
  omega

theorem markedC (a : Int) (p : Perm q) (j : Fin q) (be : bit e) :
    circuit a p (a+2,slot (140*(q:Int)) j e) =
      ⟨(a,slot (132*(q:Int)) j e),8*q+2⟩ := by
  let i := p.back j
  have pi : p.to i=j := p.right j
  have h1 := from_y (show a+1≠a+2 by omega) (140*(q:Int)) (136*(q:Int)+1) p i be
    (by unfold originX; omega)
  have h2 := from_x (show a+1≠a by omega) (132*(q:Int)) (136*(q:Int)+1) p i be
    (by unfold originX; omega)
  rw [pi] at h1 h2
  have h3 := stage_off (q:=q) (show a≠a+3 by omega) (show a≠a+2 by omega)
  have h4 := plain_off (show a≠a+2 by omega)
  have h5 := stage_off (q:=q) (show a≠a+1 by omega) (show a≠a+2 by omega)
  have bound := tick_bound p i
  simp only [circuit,stageOne,stageTwo,compose,h1,h2,h3,h4,h5,Token.mk.injEq,true_and]
  omega


theorem markedD (a : Int) (p : Perm q) (i : Fin q) (be : bit e) :
    circuit a p (a+3,slot (144*(q:Int)+1) i e) =
      ⟨(a+1,slot (120*(q:Int)+1) i e),24*q+2⟩ := by
  have h1 := stage_off (q:=q) (show a+3≠a+1 by omega) (show a+3≠a+2 by omega)
  have h2 := stage_off (q:=q) (show a+3≠a+1 by omega) (show a+3≠a by omega)
  have h3 := from_x (show a+3≠a+2 by omega) (140*(q:Int)) (144*(q:Int)+1) p i be
    (by unfold originX; omega)
  have h4 : plain (a+2) (a+1) (8*q) (a+2,slot (140*(q:Int)) (p.to i) e) =
      ⟨(a+2,slot (124*(q:Int)) (p.to i) e),16*q⟩ := by
    rw [plain_x]
    simp only [Token.mk.injEq,Prod.mk.injEq,slot,true_and]
    exact ⟨by omega,by omega⟩
  have h5 := from_y (show a+1≠a+2 by omega) (124*(q:Int)) (120*(q:Int)+1) p i be
    (by unfold originX; omega)
  have bound := tick_bound p i
  simp only [circuit,stageOne,stageTwo,compose,h1,h2,h3,h4,h5,Token.mk.injEq,true_and]
  omega

#print axioms markedA
#print axioms markedB
#print axioms markedC
#print axioms markedD
#print axioms read_slot
end Geo
