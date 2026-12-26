-- SPDX-License-Identifier: MIT
-- 将一块方盘经中间方盘装入新盘。目标格、初始格和外部牌的端点矩形同步平移。
import StairWord
namespace MDStair.Window
open ClearRows Parking OptimalSearch Belt.Reversed MDPad
set_option maxHeartbeats 1300000
variable {n m N k : Nat} {X : Normal n} {Y : Normal m} {A : Normal N}
  {p z : Pos} (V : Window n m) (W : Window m N)

theorem stack (x : Pos) :
    place n (place m W.o V.o) x=place m W.o (place n V.o x) := by
  apply Prod.ext <;> simp only [place] <;> omega

theorem down (p : Pos) :
    undo n V.o (undo m W.o p)=undo n (place m W.o V.o) p := by
  apply Prod.ext <;> simp only [undo,place] <;> omega

theorem down_old (x : Old n (place m W.o V.o) p) :
    Old n V.o (undo m W.o p) := by
  rwa [Old,down]

theorem interior (x : Old n (place m W.o V.o) p) : Core m W.o p := by
  have h := put_core W.o (V.fit _ (V.down_old W x))
  rwa [cancel_back] at h

def nest : Window n N where
  o := place m W.o V.o
  pos := V.pos
  fit _ x := W.fit _ (V.interior W x).1

theorem down_core (x : Core n (V.nest W).o p) : Core n V.o (undo m W.o p) := by
  refine ⟨V.down_old W x.1,?_⟩
  intro eq
  apply x.2
  exact (cancel_back m W.o p).symm.trans (congrArg (place m W.o) eq)

theorem down_near (x : Near k n (V.nest W).o z) : Near k n V.o (undo m W.o z) := by
  obtain ⟨p,a,b⟩ := x
  exact ⟨_,V.down_old W a,by rw [dist_undo]; exact b⟩

theorem up_near (x : Near k n (V.nest W).o z) : Near k m W.o z := by
  obtain ⟨p,a,b⟩ := x
  exact ⟨p,(V.interior W a).1,b⟩

theorem nest_label (i : Number n) : (V.nest W).label i=W.label (V.label i) := by
  apply cell_inj N
  rw [dest,dest,dest]
  exact V.stack W _

theorem copy_inside (x : V.Copy X Y) (y : W.Copy Y A) : (V.nest W).Copy X A := by
  intro i
  rw [nest_label,y,x]
  exact (V.stack W _).symm

theorem guard_inside (x : V.Guard Y) (y : W.Set Y A) : (V.nest W).Guard A := by
  intro j miss p rect inside
  by_cases e : Core m W.o (cell N j)
  · obtain ⟨i,rfl⟩ : ∃ i, W.label i=j := ⟨_,W.tag e⟩
    have exterior : ¬Core n V.o (cell m i) := by
      intro h
      apply miss
      rw [dest]
      refine ⟨?_,fun eq => h.2 (put_inj _ _ eq)⟩
      change InBoard n (undo n (place m W.o V.o) _)
      rw [←down,cancel]
      exact h.1
    apply x i exterior _ _ (V.down_core W inside)
    rw [y.marks,dest,← dist_undo m W.o _ p,← dist_undo m W.o p,dist,cancel,cancel] at rect
    exact rect
  exact y.guard _ e _ rect (V.interior W inside.1)

theorem set_inside (x : V.Set X Y) (y : W.Set Y A) : (V.nest W).Set X A :=
  ⟨V.copy_inside W x.marks y.marks,V.guard_inside W x.guard y,
    fun h => y.blank (V.interior W h.1)⟩
#print axioms set_inside
end MDStair.Window
