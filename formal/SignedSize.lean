-- SPDX-License-Identifier: MIT
-- 原顶点占八行，选择顶点占一行。将选项合并到同一列后，边长取 6H+1。
import SignedRows
namespace LoopLock.Family.Net
set_option maxHeartbeats 900000
variable {I : Type} {G : Net I} {x y : I → Bool}


def wideSide (G : Net I) : Int := 6*(G.H : Int)+1

def wideMain (G : Net I) := bands 0 G.blocks

def wideAdded (G : Net I) := bands G.blocks G.pins.length

def wideRows (G : Net I) := bands 0 G.H

def wideOwn (G : Net I) (r : Int) :=
  if r∈G.wideMain then crew 0 8 G.base r else crew G.blocks 1 G.pins r

def widePaint (G : Net I) (x : I → Bool) (r : Int) := G.signedVec x G.wideSide (G.wideOwn r)

def wideBoard (G : Net I) (x : I → Bool) : Board := puzzle G.wideSide G.wideRows (G.widePaint x)

def wideEmit (G : Net I) (x : I → Bool) (pi : List Int) :=
  Ternary.route G.wideSide G.wideRows G.wideOwn (G.signedVec x G.wideSide) zeroVec pi

theorem wideRows_pair (G : Net I) : G.wideRows=G.wideMain++G.wideAdded := by
  rw [wideRows,H,bands_split,Nat.zero_add,wideMain,wideAdded]

theorem wideMarks_pair (G : Net I) : distinct (G.wideMain++G.wideAdded) := by
  rw [←wideRows_pair]; exact bands_diff _ _

theorem wideMain_bundle (G : Net I) : Bundle 8 G.wideOwn G.base G.wideMain := by
  apply (band_bundle 0 8 G.base).substOwn
  intro r m
  exact if_pos m

theorem widePin_bundle (G : Net I) : Bundle 1 G.wideOwn G.pins G.wideAdded := by
  have e := band_bundle G.blocks 1 G.pins
  rw [Nat.mul_one] at e
  apply e.substOwn
  intro r m
  exact if_neg (fun a => (distinct_cat.mp G.wideMarks_pair).2.2 _ a m)

theorem wideOwned (G : Net I) {r : Int} (m : r∈G.wideRows) : G.wideOwn r∈G.vs := by
  rw [wideRows_pair,mem_cat] at m
  exact mem_cat.mpr (m.imp (G.wideMain_bundle.mem _) (G.widePin_bundle.mem _))

theorem wideSide_bound (h : G.Sound) :
    5≤G.wideSide ∧ G.wideSide≤48*(G.vs.length : Int)+1 := by
  have a := h.large
  rw [wideSide,H,blocks,vs,List.length_append]
  omega

theorem wideColumns (h : G.Sound) (a : G.light) : (G.size : Int)≤G.wideSide := by
  have q := fits h a
  rw [wideSide]; omega

theorem wideCost_bound (h : G.Sound) : G.K+2<G.wideSide := by
  have b := total_lt (l:=G.base) G.earn 7 (fun _ m => small_earn h m)
  have p := total_lt (l:=G.pins) G.earn 1 (fun _ m => by rw [unit_earn h m]; exact Int.le_refl _)
  have r := h.large
  rw [K,absolute,vs,isum_cat,wideSide,H,blocks]
  omega

theorem wideDesign (G : Net I) (x : I → Bool) :
    Signed G.wideSide 2 G.wideRows (indices G.size) (G.widePaint x) :=
  G.bands_layout x (Int.le_refl _) _

theorem wideRealizes (h : G.Sound) (x : I → Bool) (w : Word) :
    Reaches G.wideSide (G.wideBoard x) w ↔ Realizes G.wideSide G.wideRows (G.widePaint x) w :=
  reaches_iff (by have := (wideSide_bound h).1; omega) (fun r => G.signed_period x _ (G.wideOwn r))
    (signed_separates (G.wideDesign x))

theorem wideUnroll_all (G : Net I) {pi : List Int} (d : Order G.vs pi) :
    Order G.wideRows (unroll G.wideRows G.wideOwn pi) := by
  refine ⟨diff_unroll (bands_diff _ _) d.diff G.wideOwn,?_⟩
  intro r
  rw [mem_unroll,d.members]
  exact ⟨And.left,fun m => ⟨m,wideOwned G m⟩⟩

theorem wideRoute_ok (h : G.Sound) (a : G.light) (zalt : ∀ i, G.dest i false≠G.dest i true) (x : I → Bool)
    {pi : List Int} (d : Order G.vs pi) :
    Legal G.wideSide (G.wideEmit x pi) ∧ Reaches G.wideSide (G.wideBoard x) (G.wideEmit x pi) ∧
    ((G.wideEmit x pi).length : Int) = (G.H : Int)+2*G.absolute+2*(pieces (G.edges x) pi : Int) := by
  have pos : 0<G.wideSide := by have := (wideSide_bound h).1; omega
  have u := G.wideUnroll_all d
  have lay := G.wideDesign x
  have plan := Ternary.route_plan pos (G.bv x G.wideSide)
    (G.signed_period x G.wideSide) Ternary.ternary_zero (period_zero _) u.diff
  have done := Ternary.realize_plan (Ternary.reorder_signed lay u) plan
  refine ⟨Ternary.route_legal pos lay.canonical _,(wideRealizes h x _).mpr (done.reorder u),?_⟩
  rw [wideEmit,Ternary.route_cost (G.bv x G.wideSide) Ternary.ternary_zero,u.len (bands_diff _ _),
    signed_full_cost h zalt x (wideColumns h a) d]
  rw [wideRows,bands_size]; omega

theorem wideValid (h : G.Sound) (a : G.light) (zalt : ∀ i, G.dest i false≠G.dest i true) (x : I → Bool) :
    BoardPerm G.wideSide (G.wideBoard x) :=
  (wideRoute_ok h a zalt x (order_self h.diff)).2.1.perm (by have := (wideSide_bound h).1; omega)

theorem wideSlide (h : G.Sound) (a : G.light) (zalt : ∀ i, G.dest i false≠G.dest i true) (x : I → Bool)
    {pi : List Int} (d : Order G.vs pi) :
    let w := undo (G.wideEmit x pi)
    Legal G.wideSide w ∧ Solves G.wideSide (G.wideBoard x) w ∧
    (w.length : Int)+2=G.K+2*(pieces (G.edges x) pi : Int) := by
  obtain ⟨m,f,c⟩ := wideRoute_ok h a zalt x d
  refine ⟨m.undo_legal,f.solve,?_⟩
  rw [undo_len,c,K]; omega

#print axioms wideSlide

end LoopLock.Family.Net

