-- SPDX-License-Identifier: MIT
-- 对角二选一门。匹配时不加外格，错配时只加一格。证明从真实臂帽接圈。
import MacroPath

namespace Upper
open TileCharge Units
namespace Diagonal
open Pipe Side

def atC (o : Cell) (x y : Int) : Cell := (o.1+x,o.2+y)

def tip (o : Cell) : Bool → Cell
  | false => atC o (-1) 0
  | true => atC o 2 1

def seed (o : Cell) : Bool → Cell
  | false => atC o (-1) 1
  | true => atC o 2 0

def leaf (o : Cell) : Bool → Mark
  | false => tile (atC o (-1) 2) false false
  | true => tile (atC o 1 (-2)) true true

def bridge (o : Cell) (z : Bool) := tile o z z z

def gap (o : Cell) : Bool → Cell
  | false => atC o 0 (-1)
  | true => atC o 1 2

def ledge (o : Cell) : Bool → Cell
  | false => atC o 1 (-1)
  | true => atC o 0 2

def price (side z : Bool) : Nat := if side = z then 0 else 1

def extra (o : Cell) (side z : Bool) : Net := if side = z then [] else [.dot (gap o z)]

def center (o : Cell) (side z : Bool) : Net :=
  [.box (leaf o false),.box (leaf o true),.box (bridge o z)] ++ extra o side z

theorem leaf_edge (o : Cell) (s : Bool) : Adj (seed o s) (leaf o s).g := by
  cases s <;> simp [seed,leaf,atC,bit,Adj] <;> omega

theorem direct (o : Cell) (s : Bool) : Adj (tip o s) (bridge o s).g := by
  cases s <;> simp [tip,bridge,atC,bit,Adj] <;> omega

theorem via_gap (o : Cell) (z : Bool) :
    ledge o z ∈ (leaf o (!z)).labels ∧ Adj (ledge o z) (gap o z) ∧ Adj (gap o z) (bridge o z).g := by
  cases z <;> rw [labels] <;>
    simp [ledge,leaf,gap,bridge,gate_tile,Pad,tile,Mark.g,atC,bit,Adj] <;> omega

theorem across (o : Cell) (z s : Bool) : (bridge o s).g ∈ (bridge o z).labels := by
  rw [labels]
  cases s <;> simp [bridge,gate_tile,Pad,tile,Mark.g,atC,bit] <;> omega

theorem costs (o : Cell) (s z : Bool) :
    total Unit.boxes (center o s z) = 3 ∧ total Unit.dots (center o s z) = price s z := by
  cases s <;> cases z <;> exact ⟨rfl,rfl⟩

theorem same_marks (o : Cell) (s t z : Bool) (m : Mark) :
    Unit.box m ∈ center o s z ↔ Unit.box m ∈ center o t z := by
  cases s <;> cases t <;> cases z <;> simp [center,extra]

theorem center_packed (o : Cell) (s z : Bool) : Packed (center o s z) := by
  cases s <;> cases z <;>
    simp [center,extra,Packed,Has,box_pad,Unit.Has,Unit.tree,Tree.Has,labels,Pad,
      leaf,bridge,tile,gap,atC]
  all_goals
    first | refine ⟨?_,?_,?_⟩ | refine ⟨?_,?_⟩
  all_goals rintro ⟨x,y⟩ <;> simp <;> omega

-- 只在桥旁 4×6 小窗口需要论证各单元间互斥，管在外部可以任意弯曲。
def Window (o i : Cell) := o.1-1 ≤ i.1 ∧ i.1 ≤ o.1+2 ∧ o.2-2 ≤ i.2 ∧ i.2 ≤ o.2+3
def Rim (o i : Cell) :=
  (i.1 = o.1-1 ∧ o.2-2 ≤ i.2 ∧ i.2 ≤ o.2+1) ∨
  (i.1 = o.1+2 ∧ o.2 ≤ i.2 ∧ i.2 ≤ o.2+3)

theorem window {o i : Cell} {s z : Bool} (h : Has (center o s z) i) :
    Window o i ∧ ¬ Rim o i := by
  rcases i with ⟨x,y⟩
  cases s <;> cases z <;>
    simp [center,extra,Has,Unit.Has,Unit.tree,Tree.Has,labels,Pad,
      leaf,bridge,tile,gap,atC,Window,Rim] at h ⊢ <;> omega

variable {o : Cell} {s z : Bool} {P : Cell → Prop}

theorem leaf_lit (cl : Closed (center o s z) P) (b : Bool) (p : P (seed o b)) :
    ∀ i, i ∈ (leaf o b).labels → P i := by
  have mem : Unit.box (leaf o b) ∈ center o s z := by
    cases b <;> apply mem_cat.mpr <;> left <;> simp
  exact cl _ mem (open_by p (leaf_edge o b))

theorem bridge_lit (cl : Closed (center o s z) P)
    (a : P (tip o s)) (b : P (seed o s)) :
    (∀ i, i ∈ (bridge o z).labels → P i) ∧ All P (extra o s z) := by
  have mem : Unit.box (bridge o z) ∈ center o s z := mem_cat.mpr (.inl (by simp))
  by_cases h : s = z
  · subst s
    exact ⟨cl _ mem (open_by a (direct _ _)),by simpa [extra] using all_nil P⟩
  · have flip : s = !z := by cases s <;> cases z <;> simp_all
    obtain ⟨source,e,edge⟩ := via_gap o z
    rw [← flip] at source
    have reached := leaf_lit cl _ b _ source
    have dot : Unit.dot (gap o z) ∈ center o s z := mem_cat.mpr (.inr (by simp [extra,h]))
    have fee := dot_open cl dot (open_by reached e)
    exact ⟨cl _ mem (open_by fee edge),by
      rw [extra,if_neg h]
      exact all_cons.mpr ⟨all_dot fee,all_nil _⟩⟩

-- 经桥激活对侧，然后用对侧的种子点激活它的固定叶块。
theorem pass (cl : Closed (center o s z) P) (a : P (tip o s)) (b : P (seed o s)) :
    Open P (tip o (!s)) ∧ (P (seed o (!s)) → All P (center o s z)) := by
  obtain ⟨lit,paid⟩ := bridge_lit cl a b
  refine ⟨open_by (lit _ (across _ _ _)) (symm (direct _ _)),?_⟩
  intro p
  have both (d : Bool) : P (seed o d) := by
    cases s <;> cases d <;> first | exact b | exact p
  rw [center,all_cat]
  exact ⟨all_cons.mpr ⟨leaf_lit cl _ (both false),
    all_cons.mpr ⟨leaf_lit cl _ (both true),all_cons.mpr ⟨lit,all_nil _⟩⟩⟩,paid⟩

-- 直接在 Physical.Square 的坐标语义里读取题面。两种门的第四格保持同一标签。
open Physical

theorem labels_left {n : Nat} {B : Board n} (h : Square B (bridge o false)) :
    Contains B (atC o 0 0) (atC o 0 0) ∧ Contains B (atC o 1 1) (atC o 1 0) ∧
    Contains B (atC o 0 1) (atC o 1 1) ∧ Contains B (atC o 1 0) (atC o 0 1) := by
  simp [Square,bridge,tile,atC,Mark.a,Mark.b,Mark.d,Mark.g,Mark.u,Mark.v,bit] at h ⊢
  exact ⟨h.2.2.2,h.1,h.2.2.1,h.2.1⟩

theorem labels_right {n : Nat} {B : Board n} (h : Square B (bridge o true)) :
    Contains B (atC o 0 1) (atC o 0 0) ∧ Contains B (atC o 0 0) (atC o 1 0) ∧
    Contains B (atC o 1 1) (atC o 1 1) ∧ Contains B (atC o 1 0) (atC o 0 1) := by
  simp [Square,bridge,tile,atC,Mark.a,Mark.b,Mark.d,Mark.g,Mark.u,Mark.v,bit] at h ⊢
  exact ⟨h.2.2.1,h.1,h.2.2.2,h.2.1⟩

#print axioms pass
#print axioms center_packed
#print axioms labels_left
#print axioms labels_right
end Diagonal
end Upper
