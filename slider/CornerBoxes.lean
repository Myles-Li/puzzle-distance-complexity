-- SPDX-License-Identifier: MIT
import CapWalk
import Junction

/-!
角落的另一个等号论证。把正坐标上的第一条横切口和第一条竖切口单独拿出来。
若四个象限都被占，跨越这两条切口合计至少要三步。大于一的坐标跨度另收。
-/
namespace Physical
open TileCharge

structure ReachBox where
  x : Int
  y : Int
  right : Int
  down : Int
  both : Int

def ReachBox.valid (b : ReachBox) :=
  1 ≤ b.x ∧ 1 ≤ b.y ∧ 0 ≤ b.right ∧ 0 ≤ b.down ∧ 0 ≤ b.both

def ReachBox.holds (b : ReachBox) (p : Cell) :=
  p.1 ≤ b.x ∧ p.2 ≤ b.y ∧
  (0 < p.1 → p.2 ≤ 0 → 1 ≤ b.right) ∧
  (p.1 ≤ 0 → 0 < p.2 → 1 ≤ b.down) ∧
  (0 < p.1 → 0 < p.2 → 1 ≤ b.both)

def ReachBox.cost (b : ReachBox) := b.x + b.y - 1 + b.right + b.down + b.both

-- 向邻点扩张时，至多增加一种费用。跨第一条分界的那一步不增加高位跨度。
theorem ReachBox.add {b : ReachBox} {p q : Cell}
    (ok : b.valid) (inside : b.holds p) (outside : ¬ b.holds q) (adj : Adj p q) :
    ∃ c : ReachBox, c.valid ∧ c.cost = b.cost + 1 ∧ c.holds q ∧
      ∀ x, b.holds x → c.holds x := by
  unfold ReachBox.valid at ok
  unfold ReachBox.holds at inside outside
  unfold Adj at adj
  by_cases ex : b.x < q.1
  · refine ⟨{b with x := b.x+1},?_,?_,?_,?_⟩ <;>
      simp only [ReachBox.valid,ReachBox.cost,ReachBox.holds] <;> first | omega | (intro x hx; omega)
  by_cases ey : b.y < q.2
  · refine ⟨{b with y := b.y+1},?_,?_,?_,?_⟩ <;>
      simp only [ReachBox.valid,ReachBox.cost,ReachBox.holds] <;> first | omega | (intro x hx; omega)
  by_cases r : 0 < q.1 ∧ q.2 ≤ 0
  · refine ⟨{b with right := b.right+1},?_,?_,?_,?_⟩ <;>
      simp only [ReachBox.valid,ReachBox.cost,ReachBox.holds] <;> first | omega | (intro x hx; omega)
  by_cases d : q.1 ≤ 0 ∧ 0 < q.2
  · refine ⟨{b with down := b.down+1},?_,?_,?_,?_⟩ <;>
      simp only [ReachBox.valid,ReachBox.cost,ReachBox.holds] <;> first | omega | (intro x hx; omega)
  refine ⟨{b with both := b.both+1},?_,?_,?_,?_⟩ <;>
      simp only [ReachBox.valid,ReachBox.cost,ReachBox.holds] <;> first | omega | (intro x hx; omega)

theorem ReachBox.fill {s : List Cell} (conn : Junction.Connected s)
    (fuel : Nat) (b : ReachBox) (ok : b.valid) (t : List Cell)
    (nb : ∃ p, p ∈ t) (distinct : Unique t)
    (sub : ∀ p, p ∈ t → p ∈ s) (covered : ∀ p, p ∈ t → b.holds p)
    (budget : b.cost ≤ (t.length : Int)) (bound : s.length ≤ t.length + fuel) :
    ∃ c : ReachBox, c.valid ∧ (∀ p, p ∈ s → c.holds p) ∧ c.cost ≤ (s.length : Int) := by
  induction fuel generalizing b t with
  | zero =>
    have cap := subset_length t s distinct sub
    refine ⟨b,ok,?_,by omega⟩
    intro p hp
    by_cases seen : p ∈ t
    · exact covered _ seen
    have no := subset_length (p :: t) s ⟨seen,distinct⟩ (by
      intro x hx
      rcases List.mem_cons.mp hx with eq | old
      · exact eq.symm ▸ hp
      exact sub x old)
    rw [List.length_cons] at no
    omega
  | succ k ih =>
    by_cases done : ∀ p, p ∈ s → b.holds p
    · have cap := subset_length t s distinct sub
      exact ⟨b,ok,done,by omega⟩
    have edge : ∃ p, b.holds p ∧ ∃ q, q ∈ s ∧ Adj p q ∧ ¬ b.holds q := by
      apply Classical.byContradiction
      intro stop
      obtain ⟨r,hr⟩ := nb
      apply done
      apply conn.2 b.holds ⟨r,sub _ hr,covered _ hr⟩
      exact fun p _ hp q hq e => Classical.byContradiction
        (fun no => stop ⟨p,hp,q,hq,e,no⟩)
    obtain ⟨p,hp,q,hq,e,out⟩ := edge
    obtain ⟨c,valid,cost,added,more⟩ := ReachBox.add ok hp out e
    have fresh : q ∉ t := fun qt => out (covered _ qt)
    refine ih c valid (q :: t) ⟨q,by simp⟩ ⟨fresh,distinct⟩ ?_ ?_ ?_ ?_
    · intro x hx
      rcases List.mem_cons.mp hx with eq | old
      · exact eq.symm ▸ hq
      exact sub x old
    · intro x hx
      rcases List.mem_cons.mp hx with eq | old
      · exact eq.symm ▸ added
      exact more _ (covered x old)
    · rw [List.length_cons]
      omega
    · rw [List.length_cons]
      omega


-- X>0 的顶行及 Y>0 的左列都有点，还在第一象限到达横纵跨度中的另一极值，
-- 就至少比通常的方盒下界多一个格。X、Y 不必预先声明为精确极值。
theorem four_sectors {s : List Cell} {X Y x y a b : Int}
    (conn : Junction.Connected s) (zero : (0,0) ∈ s)
    (right : (x,0) ∈ s) (down : (0,y) ∈ s) (inner : (a,b) ∈ s)
    (rx : 0 < x) (dy : 0 < y) (ax : 0 < a) (by' : 0 < b)
    (east : X ≤ x ∨ X ≤ a) (south : Y ≤ y ∨ Y ≤ b) :
    X + Y + 2 ≤ (s.length : Int) := by
  let box : ReachBox := ⟨1,1,0,0,0⟩
  have cover : ∀ p, p ∈ [(0,0)] → box.holds p := by
    intro p hp
    simp at hp
    subst p
    unfold ReachBox.holds
    decide
  have start : ∀ p, p ∈ [(0,0)] → p ∈ s := by
    intro p hp
    simp at hp
    rwa [hp]
  obtain ⟨c,_,all,cost⟩ := ReachBox.fill conn s.length box (by unfold ReachBox.valid; decide) [(0,0)]
    ⟨(0,0),by simp⟩ (by simp [Unique]) start cover (by decide) (by simp; omega)
  have hr := all _ right
  have hd := all _ down
  have hi := all _ inner
  simp only [ReachBox.holds,ReachBox.cost] at hr hd hi cost
  have rr := hr.2.2.1 rx (by decide)
  have dd := hd.2.2.2.1 (by decide) dy
  have bb := hi.2.2.2.2 ax by'
  have rx' := hr.1
  have dy' := hd.2.1
  have ix := hi.1
  have iy := hi.2.1
  clear hr hd hi
  omega

theorem no_left_column {s : List Cell} {X Y a : Int}
    (conn : Junction.Connected s) (zero : (0,0) ∈ s)
    (right : (X,0) ∈ s) (inner : (a,Y) ∈ s)
    (w : 0 < X) (h : 0 < Y) (ax : 0 < a)
    (bound : (s.length : Int) ≤ X + Y + 1) :
    ∀ y, 0 < y → (0,y) ∉ s := by
  intro y hy down
  have excess := four_sectors (X := X) (Y := Y) conn zero right down inner w hy ax h
    (.inl (Int.le_refl _)) (.inr (Int.le_refl _))
  omega

theorem no_top_row {s : List Cell} {X Y b : Int}
    (conn : Junction.Connected s) (zero : (0,0) ∈ s)
    (down : (0,Y) ∈ s) (inner : (X,b) ∈ s)
    (w : 0 < X) (h : 0 < Y) (by' : 0 < b)
    (bound : (s.length : Int) ≤ X + Y + 1) :
    ∀ x, 0 < x → (x,0) ∉ s := by
  intro x hx right
  have excess := four_sectors (X := X) (Y := Y) conn zero right down inner hx h w by'
    (.inr (Int.le_refl _)) (.inl (Int.le_refl _))
  omega

#print axioms four_sectors
#print axioms no_left_column
#print axioms no_top_row

end Physical
