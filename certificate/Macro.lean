-- SPDX-License-Identifier: MIT
-- 4×4 大格由四个 2×2 微块组成。允许跨面时沿切向错位一格。
import Circuit

namespace Upper
open TileCharge Units

-- 以左上角和门的横纵偏移指定方块。逆时针仅在桥的第二种设置中需要。
def tile (lo : Cell) (gx gy : Bool) (ccw : Bool := false) : Mark :=
  ⟨lo,!gx,!gy,if ccw then gx != gy else gx == gy⟩

@[simp] theorem gate_tile (p : Cell) (x y z : Bool) :
    (tile p x y z).g = (p.1 + bit x,p.2 + bit y) := by
  simp [tile,Mark.g]

theorem box_pad (m : Mark) (i : Cell) : (Unit.box m).Has i ↔ Pipe.Pad m.lo i :=
  Pipe.labels m i

namespace Pipe

def Touch (a b : Cell) :=
  ((a.1 + 2 = b.1 ∨ b.1 + 2 = a.1) ∧ a.2 ≤ b.2 + 1 ∧ b.2 ≤ a.2 + 1) ∨
  ((a.2 + 2 = b.2 ∨ b.2 + 2 = a.2) ∧ a.1 ≤ b.1 + 1 ∧ b.1 ≤ a.1 + 1)

def near (a b : Cell) : Cell :=
  (a.1 + bit (decide (a.1 < b.1)), a.2 + bit (decide (a.2 < b.2)))

def stitch (a b : Cell) : Hop :=
  ⟨a,tile b (decide (b.1 < a.1)) (decide (b.2 < a.2))⟩

theorem near_in (a b : Cell) : Pad a (near a b) := by
  simp [near,bit,Pad]
  split <;> split <;> omega

theorem touch_edge {a b : Cell} (h : Touch a b) : Adj (near a b) (near b a) := by
  unfold Touch at h
  simp [near,bit,Adj]
  repeat first | (split <;> try omega) | omega

theorem stitch_ok {a b : Cell} (h : Touch a b) : (stitch a b).valid := by
  refine ⟨near a b,near_in _ _,?_⟩
  rw [stitch,show (Hop.mk a (tile b (decide (b.1 < a.1)) (decide (b.2 < a.2)))).m =
    tile b (decide (b.1 < a.1)) (decide (b.2 < a.2)) from rfl,gate_tile]
  exact touch_edge h

-- 大格内顺时针有向边用其所在外面命名。
inductive Side where
  | north
  | east
  | south
  | west
  deriving DecidableEq

namespace Side
def opp : Side → Side
  | .north => .south
  | .east => .west
  | .south => .north
  | .west => .east

def wall (p : Cell) : Side → Hop
  | .north => ⟨p,tile (p.1+2,p.2) false false⟩
  | .east => ⟨(p.1+2,p.2),tile (p.1+2,p.2+2) true false⟩
  | .south => ⟨(p.1+2,p.2+2),tile (p.1,p.2+2) true true⟩
  | .west => ⟨(p.1,p.2+2),tile p false true⟩

def cap (p : Cell) : Side → Cell
  | .north => (p.1+2,p.2)
  | .east => (p.1+3,p.2+2)
  | .south => (p.1+1,p.2+3)
  | .west => (p.1,p.2+1)

theorem cap_gate (p : Cell) (d : Side) : (wall p d).m.g = cap p d := by
  cases d <;> simp [wall,cap,bit] <;> omega

theorem ok (p : Cell) (d : Side) : (wall p d).valid := by
  rw [Hop.valid,cap_gate]
  cases d with
  | north => exact ⟨(p.1+1,p.2), by simp [Pad,wall]; omega, by simp [Adj,cap]; omega⟩
  | east => exact ⟨(p.1+3,p.2+1), by simp [Pad,wall]; omega, by simp [Adj,cap]; omega⟩
  | south => exact ⟨(p.1+2,p.2+3), by simp [Pad,wall]; omega, by simp [Adj,cap]; omega⟩
  | west => exact ⟨(p.1,p.2+2), by simp [Pad,wall]; omega, by simp [Adj,cap]; omega⟩

theorem distinct (p : Cell) {a b : Side} (ne : a ≠ b) : wall p a ≠ wall p b := by
  intro h
  have e := congrArg Hop.src h
  rcases p with ⟨x,y⟩
  cases a <;> cases b <;> simp [wall] at e ne <;> omega

def Fits (p q : Cell) : Side → Prop
  | .north => q.2+4 = p.2 ∧ p.1 ≤ q.1+1 ∧ q.1 ≤ p.1+1
  | .east => p.1+4 = q.1 ∧ p.2 ≤ q.2+1 ∧ q.2 ≤ p.2+1
  | .south => p.2+4 = q.2 ∧ p.1 ≤ q.1+1 ∧ q.1 ≤ p.1+1
  | .west => q.1+4 = p.1 ∧ p.2 ≤ q.2+1 ∧ q.2 ≤ p.2+1

theorem fit_stitches {p q : Cell} {d : Side} (h : Fits p q d) :
    Touch (wall p d).src (wall q d.opp).dst ∧
    Touch (wall q d.opp).src (wall p d).dst := by
  cases d <;> simp [Fits,Touch,wall,Hop.dst,opp,tile] at * <;> omega

end Side
open Side

def macro4 (p : Cell) := [wall p north,wall p east,wall p south,wall p west]

theorem macro_loop (p : Cell) : Loop (macro4 p) :=
  ⟨p,.step (ok _ north) (.step (ok _ east) (.step (ok _ south) (.step (ok _ west) .nil)))⟩

theorem macro_walls (p : Cell) (d : Side) : wall p d ∈ macro4 p := by
  cases d <;> simp [macro4]

theorem macro_packed (p : Cell) : Packed (net (macro4 p)) := by
  simp only [macro4,net_cons,Packed,has_cons,box_pad,Pad,wall,tile]
  simp [net,Packed,Has,box_pad,Pad]
  refine ⟨?_,?_,?_⟩ <;> intro i <;> omega

def Big (p i : Cell) := p.1 ≤ i.1 ∧ i.1 ≤ p.1+3 ∧ p.2 ≤ i.2 ∧ i.2 ≤ p.2+3

theorem macro_has (p i : Cell) : Has (net (macro4 p)) i ↔ Big p i := by
  simp only [macro4,net_cons,has_cons,box_pad,Pad,wall,tile,Big]
  simp [net,Has] <;> omega

theorem Side.wall_inj {p q : Cell} {d e : Side} (eq : wall p d = wall q e) :
    p = q ∧ d = e := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨z,w⟩
  have f := congrArg Hop.src eq
  have g := congrArg Hop.dst eq
  cases d <;> cases e <;> simp [wall,Hop.dst,tile] at f g ⊢ <;> omega

theorem Side.weld {p q : Cell} {d : Side} (h : Fits p q d) {s t : List Hop}
    (ls : Loop s) (lt : Loop t) (a : wall p d ∈ s) (b : wall q d.opp ∈ t) :
    ∃ u, Loop u ∧ SameSpace (net s ++ net t) (net u) ∧
      (∀ e ∈ s, e ≠ wall p d → e ∈ u) ∧ (∀ e ∈ t, e ≠ wall q d.opp → e ∈ u) := by

  obtain ⟨h₁,h₂⟩ := fit_stitches h
  obtain ⟨u,loop,sp,old,new,_⟩ := ls.splice lt a b
    (p := stitch (wall p d).src (wall q d.opp).dst)
    (q := stitch (wall q d.opp).src (wall p d).dst)
    ⟨rfl,rfl,stitch_ok h₁⟩ ⟨rfl,rfl,stitch_ok h₂⟩
  exact ⟨u,loop,sp,old,new⟩

#print axioms Side.weld
#print axioms macro_packed
#print axioms macro_has
end Pipe
end Upper
