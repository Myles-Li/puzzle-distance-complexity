-- SPDX-License-Identifier: MIT
import BeltReady

/-! 从五个坐标参数生成一圈的真实走法，逐步核账，并证明下一圈的方向条件。 -/
open ClearRows OptimalSearch Parking
namespace Belt

variable {T : Type} {d : Data T} {x y z : Box T} {a u w c r j v : Int}

theorem corner (ok : Solid d.n x) (start : x.2 = (a,u))
    (dir : (v=1 ∧ u≤w) ∨ (v= -1 ∧ w≤u)) (dest : InBoard d.n (a,w))
    (g : Guard d true x a v u w)
    (turn : InBoard d.n (r,w)) (neigh : a+1=r ∨ r+1=a) :
    ∃ y, Paid d x y ((w-u).natAbs+1) 1 0 ∧ y.2=(r,w) ∧
      ∀ i, y.1 i = dropAt (a,w) (r,w) (push a v u w (x.1 i)) := by
  obtain ⟨p,paid,b,h⟩ := line ok start dir dest g
  have last := vertical_step paid.solid turn (by rw [b]; exact .inr ⟨rfl,neigh⟩)
    (by rw [b])
  refine ⟨next p (r,w),paid.trans last,rfl,?_⟩
  intro i
  simp only [next,scatter,h i,b,dropAt]

-- 先走到槽位，向上绕一格，回到中行。
theorem archive (s : Slot u w c) (l : LaneOK d a u w) (ok : Solid d.n x)
    (blank : x.2=(a,u)) (rdy : Ready d a u w x) :
    ∃ y, Paid d x y ((c-u).natAbs+3) 2 0 ∧ y.2=(a,c+1) ∧
      ∀ i, y.1 i = storeAt a u c (x.1 i) := by
  have left := s.left
  have right := s.right
  obtain ⟨p,pay,b,h⟩ := corner (r:=a-1) ok blank (.inl ⟨rfl,by omega⟩)
    (l.cell (by omega) (by omega)) (Guard_first s l rdy)
    (l.cell (by omega) (by omega)) (.inr (by omega))

  obtain ⟨y,q,b',h'⟩ := corner (r:=a) pay.solid b (.inl ⟨rfl,by omega⟩)
    (l.cell (by omega) (by omega)) (Guard_archive s l rdy h)
    (l.cell (by omega) (by omega)) (.inl (by omega))
  refine ⟨y,(pay.trans q).widen (by omega) (by decide) (by decide),b',?_⟩
  intro i
  rw [h',h]
  rfl

theorem cross (s : Slot u w c) (l : LaneOK d a u w) (ok : Solid d.n x)
    (blank : x.2=(a,u)) (rdy : Ready d a u w x) :
    ∃ y, Paid d x y ((w-u).natAbs+3) 3 0 ∧ y.2=(a+1,w) ∧
      ∀ i, y.1 i = mid a u w c (x.1 i) := by
  have left := s.left
  have right := s.right
  obtain ⟨p,pay,b,h⟩ := archive s l ok blank rdy
  obtain ⟨y,q,b',h'⟩ := corner (r:=a+1) pay.solid b (.inl ⟨rfl,by omega⟩)
    (l.cell (by omega) (by omega)) (Guard_second s l rdy h)
    (l.cell (by omega) (by omega)) (.inl rfl)
  refine ⟨y,(pay.trans q).widen (by omega) (by decide) (by decide),b',?_⟩
  intro i
  rw [h',h]
  rfl

theorem cycle (s : Slot u w c) (l : LaneOK d a u w) (ok : Solid d.n x)
    (blank : x.2=(a,u)) (rdy : Ready d a u w x) :
    ∃ y, Paid d x y (2*d.n+3) 4 0 ∧ y.2=(a,u+1) ∧
      (∀ i, y.1 i = lap a u w c (x.1 i)) ∧ Ready d a (u+1) (w-1) y := by
  have left := s.left
  have right := s.right
  obtain ⟨p,pay,b,h⟩ := cross s l ok blank rdy
  obtain ⟨y,q,b',h'⟩ := corner (r:=a) pay.solid b (.inr ⟨rfl,by omega⟩)
    (l.cell (by omega) (by omega)) (Guard_return s l rdy h)
    (l.cell (by omega) (by omega)) (.inr rfl)
  have act : ∀ i, y.1 i = lap a u w c (x.1 i) := by
    intro i
    rw [h',h]
    rfl
  refine ⟨y,(pay.trans q).widen ?_ (by decide) (by decide),b',act,?_⟩
  · have lo := l.outerL
    have low := l.start
    have hi := l.outerR
    have high := l.last
    omega
  · intro i
    rw [act i]
    exact good_lap s (rdy i)

#print axioms cycle
end Belt

