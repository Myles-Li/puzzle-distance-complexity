-- SPDX-License-Identifier: MIT
import BeltLine

/-!
一圈的符号作用。中间行从 u 到 w，借上一行的 c,c+1 两格存档。
下一行只回到 u+1，所以一圈完成后空格已到下一圈的起点，无需再前进一步。
-/
open ClearRows OptimalSearch Parking
namespace Belt

variable {a u w c j r : Int}

structure Slot (u w c : Int) : Prop where
  left : u+2 ≤ c
  right : c+2 ≤ w

def dropAt (x y p : P) : P := if p=y then x else p

def init (a u c : Int) (p : P) :=
  dropAt (a,c) (a-1,c) (push a 1 u c p)

def storeAt (a u c : Int) (p : P) :=
  dropAt (a-1,c+1) (a,c+1) (push (a-1) 1 c (c+1) (init a u c p))

def mid (a u w c : Int) (p : P) :=
  dropAt (a,w) (a+1,w) (push a 1 (c+1) w (storeAt a u c p))

def lap (a u w c : Int) (p : P) :=
  dropAt (a+1,u+1) (a,u+1) (push (a+1) (-1) w (u+1) (mid a u w c p))

theorem initC (a u c j : Int) :
    init a u c (a-1,j) = if j=c then (a,c) else (a-1,j) := by
  unfold init
  rw [push_off (by simp only; omega)]
  simp [dropAt]

theorem initA (a u c j : Int) :
    init a u c (a,j) = (a,if u<j ∧ j≤c then j-1 else j) := by
  unfold init push Along dropAt
  simp
  split <;> simp <;> omega

theorem initOther (ne : r≠a) (nc : r≠a-1) : init a u c (r,j) = (r,j) := by
  simp [init,push,ne,nc,dropAt]

theorem storeC (a u c j : Int) :
    storeAt a u c (a-1,j) = if j=c then (a,c) else
      if j=c+1 then (a-1,c) else (a-1,j) := by
  have q : a≠a-1 := by omega
  have z : a-1≠a := Ne.symm q
  unfold storeAt
  rw [initC]
  by_cases e : j=c
  · simp [e,push,q,dropAt]; omega
  rw [if_neg e]
  by_cases f : j=c+1
  · subst j
    simp [push,Along,dropAt,z,e,show c<c+1 by omega]
  rw [if_neg f,push_off (by simp [Along]; omega)]
  simp [dropAt,z,e]

theorem storeA (a u c j : Int) :
    storeAt a u c (a,j) = if j=c+1 then (a-1,c+1) else
      (a,if u<j ∧ j≤c then j-1 else j) := by
  unfold storeAt
  rw [initA,push_off (by simp only; omega)]
  simp [dropAt]
  repeat first | rfl | omega | split

theorem storeOther (ne : r≠a) (nc : r≠a-1) : storeAt a u c (r,j) = (r,j) := by
  simp [storeAt,initOther ne nc,push,ne,nc,dropAt]

theorem midC (a u w c j : Int) :
    mid a u w c (a-1,j) = if j=c then (a,c) else
      if j=c+1 then (a-1,c) else (a-1,j) := by
  unfold mid
  rw [storeC]
  have z : a-1≠a := by omega
  have q : a-1≠a+1 := by omega
  split
  · rw [push_off (by simp [Along]; omega)]
    simp [dropAt]; omega
  split <;> simp [push,z,q,dropAt]

theorem midA (s : Slot u w c) (a j : Int) :
    mid a u w c (a,j) = if j=c+1 then (a-1,c+1) else
      (a,if u<j ∧ j≤w then j-1 else j) := by
  obtain ⟨l,r⟩ := s
  have z : a-1≠a := by omega
  have q : a-1≠a+1 := by omega
  have t : a≠a+1 := by omega
  unfold mid
  rw [storeA]
  split
  · simp [push,z,q,dropAt]
  by_cases hj : u<j ∧ j≤c
  · simp [hj,push,Along,dropAt,t,show ¬c+1 < j-1 by omega,show u<j ∧ j≤w by omega]
  · simp only [if_neg hj]
    by_cases g : c+1<j ∧ j≤w
    · simp [g,push,Along,dropAt,t,show u<j ∧ j≤w by omega]
    · simp [g,push,Along,dropAt,t,show ¬(u<j ∧ j≤w) by omega]

theorem midB (a u w c j : Int) :
    mid a u w c (a+1,j) = if j=w then (a,w) else (a+1,j) := by
  have b : a+1 ≠ a := by omega
  have e : a+1 ≠ a-1 := by omega
  simp [mid,storeOther b e,push,b,dropAt]

theorem midOther (ne : r≠a) (nc : r≠a-1) (nb : r≠a+1) :
    mid a u w c (r,j) = (r,j) := by
  simp [mid,storeOther ne nc,push,ne,nb,dropAt]

theorem lapC (s : Slot u w c) (a j : Int) :
    lap a u w c (a-1,j) = if j=c then (a,c) else
      if j=c+1 then (a-1,c) else (a-1,j) := by
  have l := s.left
  have z : a-1≠a := by omega
  have q : a-1≠a+1 := by omega
  have t : a≠a+1 := by omega
  unfold lap
  rw [midC]
  split
  · simp [push,dropAt,t,show c≠u+1 by omega]
  split <;> simp [push,z,q,dropAt]

theorem lapA (s : Slot u w c) (a j : Int) :
    lap a u w c (a,j) = if j=c+1 then (a-1,c+1) else
      if j=u+2 then (a+1,u+1) else (a,if u<j ∧ j≤w then j-1 else j) := by
  obtain ⟨l,r⟩ := s
  have z : a-1≠a := by omega
  have q : a-1≠a+1 := by omega
  have t : a≠a+1 := by omega
  unfold lap
  rw [midA ⟨l,r⟩]
  split
  · simp [push,z,q,dropAt]
  simp [push,t,dropAt]
  split <;> split <;> first | rfl | split <;> first | rfl | omega

theorem lapB (s : Slot u w c) (a j : Int) :
    lap a u w c (a+1,j) = if j=w then (a,w) else
      (a+1,if u+1≤j ∧ j<w then j+1 else j) := by
  obtain ⟨l,r⟩ := s
  have t : a≠a+1 := by omega
  unfold lap
  rw [midB]
  split
  · simp [push,dropAt,t,show w≠u+1 by omega]
  by_cases jp : u+1≤j ∧ j<w <;>
    simp [push,Along,dropAt,jp,Ne.symm t,Int.sub_neg]

theorem lapOther (ne : r≠a) (nc : r≠a-1) (nb : r≠a+1) :
    lap a u w c (r,j) = (r,j) := by
  simp [lap,midOther ne nc nb,push,ne,nb,dropAt]

-- 末盘的档案格 c+1 保留上一步中行 c+1 的标签。
theorem deposited (s : Slot u w c) (a : Int) :
    lap a u w c (a,c+1) = (a-1,c+1) := by simp [lapA s]

-- 槽号均为隔一列选取。后续别的槽不能改写这个档案。
theorem kept {p : Int} (s : Slot u w c) (e : p+1≠c) (f : p≠c) (a : Int) :
    lap a u w c (a-1,p+1) = (a-1,p+1) := by
  simp [lapC s,e,f]

-- 比较两个圈序首次选了不同槽的时刻。被其中一边存档的牌，
-- 在另一边始终留在更左侧，或者落在下一行不再移动的左端。
def Left (a u h : Int) (p : P) :=
  p.2 ≤ h ∧ (p.1=a ∨ p.1=a-1 ∨ (p.1=a+1 ∧ p.2 ≤ u))

theorem skipped {h : Int} (s : Slot u w c) (t : Slot u w h) (ne : h ≠ c) (a : Int) :
    Left a (u+1) h (lap a u w c (a,h+1)) := by
  have l := t.left
  have r := t.right
  rw [lapA s,if_neg (by omega),if_neg (by omega),if_pos (by omega)]
  simp [Left]

theorem left_lap {h : Int} {p : P} (s : Slot u w c) (keep : Left a u h p) :
    Left a (u+1) h (lap a u w c p) := by
  rcases p with ⟨r,j⟩
  have l := s.left
  have e := s.right
  simp only [Left] at keep
  rcases keep with ⟨low,rfl|rfl|⟨rfl,lt⟩⟩
  · rw [lapA s]
    split
    · simp [Left]; omega
    split
    · simp [Left]; omega
    split <;> simp [Left] <;> omega
  · rw [lapC s]
    split
    · simp [Left]; omega
    split <;> simp [Left] <;> omega
  · rw [lapB s,if_neg (by omega),if_neg (by omega)]
    simp [Left]; omega

end Belt

