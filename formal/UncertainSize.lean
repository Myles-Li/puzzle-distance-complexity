-- SPDX-License-Identifier: MIT
-- 普通点各八行，选择点各一行。输入两表和阈值使用共同的边长。
import UncertainCost
import LoopDistance
namespace LoopLock.Family.Net
set_option maxHeartbeats 900000
variable {I : Type} {G : Net I} {x y : I → Bool}

def blocks (G : Net I) := G.base.length*8
def H (G : Net I) := G.blocks+G.pins.length
def side (G : Net I) : Int := 3*(G.H : Int)+1
def K (G : Net I) : Int := (G.H : Int)+2*G.absolute+2

def main (G : Net I) := marks 0 G.blocks
def added (G : Net I) := marks G.blocks G.pins.length
def rows (G : Net I) := marks 0 G.H
def own (G : Net I) (r : Int) :=
  if r∈G.main then owners 0 8 G.base r else owners G.blocks 1 G.pins r
def paint (G : Net I) (x : I → Bool) (r : Int) := vec G.side (G.tabs x) (G.own r)
def board (G : Net I) (x : I → Bool) : Board := puzzle G.side G.rows (G.paint x)
def emit (G : Net I) (x : I → Bool) (pi : List Int) :=
  route G.side G.rows G.own (vec G.side (G.tabs x)) zeroVec pi

theorem rows_pair (G : Net I) : G.rows=G.main++G.added := by
  rw [rows,H,marks_split,Nat.zero_add,main,added]

theorem marks_pair (G : Net I) : distinct (G.main++G.added) := by
  rw [←rows_pair]; exact marks_diff _ _

theorem main_bundle (G : Net I) : Bundle 8 G.own G.base G.main := by
  apply (actual_bundle 0 8 G.base).substOwn
  intro r m
  exact if_pos m

theorem pin_bundle (G : Net I) : Bundle 1 G.own G.pins G.added := by
  have e := actual_bundle G.blocks 1 G.pins
  rw [Nat.mul_one] at e
  apply e.substOwn
  intro r m
  exact if_neg (fun a => (distinct_cat.mp G.marks_pair).2.2 _ a m)

theorem owned (G : Net I) {r : Int} (m : r∈G.rows) : G.own r∈G.vs := by
  rw [rows_pair,mem_cat] at m
  exact mem_cat.mpr (m.imp (G.main_bundle.mem _) (G.pin_bundle.mem _))

theorem side_bound (h : G.Sound) :
    3≤G.side ∧ G.side≤24*(G.vs.length : Int)+1 := by
  have a := h.large
  rw [side,H,blocks,vs,List.length_append]
  omega

def light (G : Net I) := G.ids.length≤G.base.length

theorem fits (h : G.Sound) (a : G.light) : G.size≤G.H := by
  have g := h.graphs (no I)
  have b := total_lt (degree (G.edges (no I))) 4 g.degree_bound
  rw [handshake g,edges,List.length_append,List.length_map,
    vs,List.length_append,pins,List.length_map] at b
  rw [size,H,blocks,pins,List.length_map]
  unfold light at a
  omega

theorem columns (h : G.Sound) (a : G.light) : (G.size : Int)≤G.side := by
  have q := fits h a
  rw [side]; omega

theorem cost_bound (h : G.Sound) : G.K+2<G.side := by
  have b := total_lt (l:=G.base) G.earn 7 (fun _ m => small_earn h m)
  have p := total_lt (l:=G.pins) G.earn 1 (fun _ m => by rw [unit_earn h m]; exact Int.le_refl _)
  have r := h.large
  rw [K,absolute,vs,isum_cat,side,H,blocks]
  omega

theorem design (G : Net I) (x : I → Bool) :
    Layout G.side 1 G.rows (indices G.size) (G.paint x) := by
  rw [←tab_len G x]
  exact marks_layout (Int.le_refl _) _ _

theorem realizes (h : G.Sound) (x : I → Bool) (w : Word) :
    Reaches G.side (G.board x) w ↔ Realizes G.side G.rows (G.paint x) w :=
  reaches_iff (by have := (side_bound h).1; omega) (fun _ => vec_period _ _ _)
    (layout_separates (G.design x))

theorem unroll_all (G : Net I) {pi : List Int} (d : Order G.vs pi) :
    Order G.rows (unroll G.rows G.own pi) := by
  refine ⟨diff_unroll (marks_diff _ _) d.diff G.own,?_⟩
  intro r
  rw [mem_unroll,d.members]
  exact ⟨And.left,fun m => ⟨m,owned G m⟩⟩

theorem route_ok (h : G.Sound) (a : G.light) (x : I → Bool)
    {pi : List Int} (d : Order G.vs pi) :
    Legal G.side (G.emit x pi) ∧ Reaches G.side (G.board x) (G.emit x pi) ∧
    ((G.emit x pi).length : Int) = (G.H : Int)+2*G.absolute+2*(pieces (G.edges x) pi : Int) := by
  have pos : 0<G.side := by have := (side_bound h).1; omega
  have u := G.unroll_all d
  have lay := G.design x
  have plan := route_plan pos (vec_binary G.side (G.tabs x))
    (vec_period G.side (G.tabs x)) binary_zero (period_zero _) u.diff
  have done := realize_plan (lay.reorder u) plan
  refine ⟨route_legal pos lay.canonical _,(realizes h x _).mpr (done.reorder u),?_⟩
  rw [emit,route_cost (vec_binary _ _) binary_zero,u.len (marks_diff _ _),
    full_cost h _ (columns h a) d]
  rw [rows,marks_size]; omega

theorem valid (h : G.Sound) (a : G.light) (x : I → Bool) :
    BoardPerm G.side (G.board x) :=
  (route_ok h a x (order_self h.diff)).2.1.perm (by have := (side_bound h).1; omega)

theorem slide (h : G.Sound) (a : G.light) (x : I → Bool)
    {pi : List Int} (d : Order G.vs pi) :
    let w := undo (G.emit x pi)
    Legal G.side w ∧ Solves G.side (G.board x) w ∧
    (w.length : Int)+2=G.K+2*(pieces (G.edges x) pi : Int) := by
  obtain ⟨m,f,c⟩ := route_ok h a x d
  refine ⟨m.undo_legal,f.solve,?_⟩
  rw [undo_len,c,K]; omega

#print axioms slide
#print axioms valid
#print axioms side_bound
end LoopLock.Family.Net

