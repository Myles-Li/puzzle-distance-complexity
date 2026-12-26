-- SPDX-License-Identifier: MIT
-- 跟踪一条普通单位边在真实棋盘上的覆盖点，取覆盖它的方块中的错位标签。
import TileOutpost
namespace TileNet.Distant
open TileCharge Physical Upper Upper.Forge Upper.Pipe Upper.Units
variable {r : Grid.Kit} {n v j : Nat} {e : Segment}

theorem lane (h : Spec r n) (e : Segment) (j : Nat) :
    let x := atLine r e (front r j false e)
    r.size.L*(e.low.1+e.low.2)≤x.1+x.2 := by
  let x := atLine r e (front r j false e)
  have inside : Grid.Lane r.drawing r.plan r.size e.axis e.low x :=
    Run.lane h (endpoints h j false e).1 (by simp only [Big,x]; omega)
  have z := Grid.trim_ge r.drawing r.plan e.low
  change r.size.L*(e.low.1+e.low.2)≤x.1+x.2
  rw [Int.mul_add]
  cases u : e.axis <;> simp only [Grid.Lane,Grid.Scale.row,u,along,across] at inside <;>
    simp at inside <;> omega

theorem box_close (m : Mark) (x : Cell) (hit : (Unit.box m).Has x) :
    x.1+x.2≤m.b.1+m.b.2+2 := by
  have t := (box_pad m x).mp hit
  unfold Pad at t
  cases a : m.fx <;> cases b : m.fy <;> cases c : m.rev <;>
    simp [Mark.b,Mark.u,Mark.v,a,b,c,bit] <;> omega

theorem box_in_lane (a : Rod r j) (h : Spec r n) (hj : j∈r.rest)
    (plain : r.post j=none) (used : e.Used r j) :
    ∃ m, Unit.box m ∈ a.sets none ∧ r.size.L*(e.low.1+e.low.2)≤m.b.1+m.b.2+2 := by
  cases a with
  | empty out => contradiction
  | marked _ tag => simp [plain] at tag
  | ordinary tag b wire built wound =>
    let x := atLine r e (front r j false e)
    have field : Field r j false x := ⟨e,⟨used,by rw [tag];trivial⟩,(endpoints h _ _ _).1⟩
    have hit : Has (net wire) x := (wound.cover x).mpr
      ((built.2.1 _).mpr ⟨x,field,by unfold Big; omega⟩)
    obtain ⟨u,mem,yes⟩ := hit
    cases u with
    | dot => exact False.elim (net_no_dot mem)
    | box m => exact ⟨m,mem,Int.le_trans (lane h e j) (box_close m x yes)⟩

theorem displaced (a : Factory r) (h : Spec r n) (names : Named r)
    (empty : ∀ t, r.post t=none) (real : r.drawing.real v)
    {β : Pos n} (home : emb β=corner0) :
    let p := (r.drawing.fork v).pos
    ∃ x, a.kit.raw.paint β x≠x ∧
      r.size.L*(p.1+p.2-1)≤(MD (emb β) (emb x) : Int)+2 := by
  obtain ⟨k,hit,mem⟩ := ordinary h names real
  obtain ⟨edge,path,bound⟩ := arm h real hit
  obtain ⟨m,box,loc⟩ := box_in_lane (a.rod k) h mem (empty k) path
  have kit := a.ready h
  have member : Unit.box m∈a.kit.bank k := by
    change Unit.box m∈a.bank none k
    rw [a.other h none mem]
    exact box
  have active : m∈a.kit.plan.marks := by
    rw [RootPlan.marks]
    exact List.mem_append_of_mem_right _ (kit.normal_body mem member)
  obtain ⟨x,atPos,label⟩ := ((kit.static home).square m active).1
  refine ⟨x,?_,?_⟩
  · intro eq
    rw [eq,atPos] at label
    have dist := m.distances.1
    rw [←label] at dist
    simp [MD] at dist
  have scale := Int.le_trans (Int.mul_le_mul_of_nonneg_left
    (show (r.drawing.fork v).pos.1+(r.drawing.fork v).pos.2-1≤edge.low.1+edge.low.2 by omega) (Int.le_of_lt r.size.positive)) loc
  rw [home,atPos]
  unfold MD corner0
  omega

#print axioms box_in_lane
#print axioms displaced
end TileNet.Distant



