-- SPDX-License-Identifier: MIT
-- 独立反射两个坐标轴，再作整数平移，保持邻接、无重和所在方块。
import MDPatterns
namespace MDGrid
open MDScene MDVisit
variable {T C : Type} [DecidableEq T] [DecidableEq C]
variable {a b : Spot} {m : Mount} {l : List Spot} {p q : Block}

theorem place_inj (m : Mount) {x y : Spot} (e : m.atCell x=m.atCell y) : x=y := by
  obtain ⟨u,v⟩ := Prod.mk.inj e
  cases hx : m.flipX <;> cases hy : m.flipY <;>
    simp only [hx,hy,if_true,if_false,Bool.false_eq_true] at u v <;> apply Prod.ext <;> omega

theorem moved_adj (m : Mount) (h : adj a b) : adj (m.atCell a) (m.atCell b) := by
  unfold adj at *
  unfold Mount.atCell
  cases m.flipX <;> cases m.flipY <;> simp only [if_true,if_false,Bool.false_eq_true] <;> omega

theorem moved_chain (m : Mount) (h : chain adj a l b) :
    chain adj (m.atCell a) (l.map m.atCell) (m.atCell b) := by
  induction l generalizing a with
  | nil => exact moved_adj _ h
  | cons x l ih => exact ⟨moved_adj m h.1,ih h.2⟩

theorem moved_fresh (m : Mount) (f : Fresh l) : Fresh (l.map m.atCell) := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    refine ⟨?_,ih f.2⟩
    intro e
    obtain ⟨y,n,h⟩ := List.mem_map.mp e
    exact f.1 (place_inj _ h ▸ n)

def install (m : Mount) (a : Part) : Part :=
  ⟨m.atCell a.start,a.mid.map m.atCell,m.atCell a.stop⟩

theorem installed (m : Mount) (a : Part) : (install m a).cells = a.cells.map m.atCell := by
  simp [install,Part.cells,List.map_append]

def base (q : Block) := center q.1 q.2

def here (p : Block) (a : Spot) :=
  (base p).1 - 8 ≤ a.1 ∧ a.1 ≤ (base p).1 + 8 ∧
  (base p).2 - 8 ≤ a.2 ∧ a.2 ≤ (base p).2 + 8

theorem here_moved (u : m.base = base p) (h : Patch.box a) : here p (m.atCell a) := by
  unfold here Mount.atCell
  rw [u]
  unfold Patch.box at h
  cases m.flipX <;> cases m.flipY <;> simp only [if_true,if_false,Bool.false_eq_true] <;> omega

theorem here_unique (h : here p a) (k : here q a) : p=q := by
  simp only [here,base,center] at h k
  apply Prod.ext <;> omega

def below (n : Nat) (a : Spot) := inside n a ∧ 32 ≤ a.2

theorem here_fits {w : Nat} (h : here p a) (x : p.1 < w) (y : p.2 < w)
    (pos : p.1=0 → 0 ≤ a.1) : below (17*w+55) a := by
  simp only [here,base,center] at h
  unfold below inside
  by_cases e : p.1=0
  · have := pos e
    omega
  omega

def splice {X : Type} (m : Mount) (x : X) (b : Bool) : Rope X :=
  .more (install m (Patch.pre b)) (x,b) (.done (install m (Patch.post b)))

theorem splice_cells {X : Type} (m : Mount) (x : X) (b : Bool) :
    (splice m x b).cells = (Patch.flank b).map m.atCell := by
  simp [splice,Rope.cells,Patch.flank,installed,List.map_append]

theorem splice_link (N : MDFlow.Net T C) (x : Crossing N) (b : Bool) :
    Rope.Linked (xport N) (splice (crossMount N x) x b) := by
  obtain ⟨a,c⟩ := Patch.pair_good b
  exact ⟨moved_chain _ a.1,congrArg (crossMount N x).atCell (Patch.first b),congrArg (crossMount N x).atCell (Patch.last b),
    moved_chain _ c.1⟩

end MDGrid

