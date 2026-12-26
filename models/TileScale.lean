-- SPDX-License-Identifier: MIT
-- 直接由整数绘图的格点单射控制所有交口数，无需假定输出程序等于某条固定的化简序列。
import TileReady
namespace TileNet.Frame.Site
open AIG DirectedTRVB TileCharge
variable {I G W : Type} [DecidableEq I] [DecidableEq G]
    {d : Circuit I G} {ii : Enum I} {gg : Enum G} {z : I}

theorem mapped_cells (f : W → Cell) (inj : ∀ i j, f i=f j → i=j) (xs : List W)
    (ok : Apart xs) : Unique (xs.map f) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨?_,ih ok.2⟩
    intro hit
    obtain ⟨y,mem,eq⟩ := List.mem_map.mp hit
    exact ok.1 (inj _ _ eq ▸ mem)

theorem area (e : Enum W) {a : RibbonLayout.Drawing W} {g : Digraph W} {s : Int}
    (h : a.Valid g s) : e.seq.length+1≤s.toNat*s.toNat := by
  let f := fun v : Option W => a.loc (v,false)
  have inj : ∀ i j, f i=f j → i=j := fun i j eq =>
    congrArg Prod.fst (h.unique (i,false) (j,false) eq)
  let u := FormulaCompile.option e
  have cnt := mapped_cells f inj u.seq u.clean
  have sub : ∀ x, x ∈ u.seq.map f → x ∈ grid 0 0 s.toNat s.toNat := by
    intro x mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    have box := h.vertices (i,false)
    unfold RibbonLayout.InBox at box
    rw [grid_mem,Int.toNat_of_nonneg (show 0≤s by omega)]
    simp only [f,Int.zero_add]
    exact box
  have le := subset_length _ _ cnt sub
  simpa only [grid_count,u,FormulaCompile.option,List.length_map,List.length_cons] using le

def outerBound (ii : Enum I) (gg : Enum G) :=
  500+100*ports ii gg+200*(ports ii gg*ports ii gg)

theorem fits (d : Circuit I G) (ii : Enum I) (gg : Enum G) (z : I) :
    (AIG.Frame.side d ii gg z).toNat ≤ outerBound ii gg := by
  have bound := (braid_length d ii gg z).1
  unfold AIG.Frame.side RibbonLayout.frameBound RibbonLayout.H outerBound
  have eq : (500 + 100*(ports ii gg:Int) + 400*((AIG.Frame.grid d ii gg z).length:Int)).toNat =
      500 + 100*ports ii gg + 400*(AIG.Frame.grid d ii gg z).length := by
    have p : 0 ≤ (500 + 100*(ports ii gg:Int) + 400*((AIG.Frame.grid d ii gg z).length:Int)) := by
      omega
    have r := Int.toNat_of_nonneg p
    omega
  rw [eq]
  omega

def polynomial (ii : Enum I) (gg : Enum G) (m : Nat) :=
  let L := outerBound ii gg
  4000000*((m+1)*(4*(L*L)+2)*(2*L+1))

theorem span_cap (b : AIG.Frame.Blueprint d ii gg z) (m : Nat) :
    width b m ≤ polynomial ii gg m := by
  have cap := fits d ii gg z
  have verts := Nat.le_trans (area b.names b.ok) (Nat.mul_le_mul cap cap)
  let L := outerBound ii gg
  change (closedData b.q).seq.length+1≤L*L at verts
  have leg : 4*(closedData b.q).seq.length+2≤4*(L*L)+2 := by omega
  have vert : wide d ii gg z+1≤2*L+1 := by unfold wide; change _≤L at cap; omega
  exact Nat.le_trans (closedSpan_le b.q m _) (Nat.mul_le_mul_left _
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ leg) vert))

theorem small_of_diagram (l : Layers d)
    (b : AIG.Frame.Blueprint (Guard.circuit d) (FormulaCompile.option ii)
      (FormulaCompile.option gg) none) :
    let n := width b 0
    n≤polynomial (FormulaCompile.option ii) (FormulaCompile.option gg) 0 ∧
    Bounded n (∃ x, eval l x=true) :=
  ⟨span_cap b 0,bare l b⟩

#print axioms area
#print axioms fits
#print axioms span_cap
#print axioms small_of_diagram
end TileNet.Frame.Site
