-- SPDX-License-Identifier: MIT
-- 复用 AIG.Frame.braid 的唯一装配稿。除枚举与已核方片布局外，无须给另一份接线程序。
import TileDimension
import TileCaps
namespace TileNet.Frame
open AIG DirectedTRVB FormulaCompile
variable {I G : Type} [DecidableEq I] [DecidableEq G]
    {d : Circuit I G} {is : Enum I} {gs : Enum G} {z : I}
    {m s : Nat} {a : Tiles.Map}

def Blue (q : AIG.Frame.Done d is gs z) (a : Tiles.Map) (s : Nat) :=
  letI := q.eq
  Layout (closedData q) (Bosboom.collapsed q.net q.mark (AIG.Frame.anchor z)) true a ∧
    a.Verified (s:Int) P Q ∧ a.Fibers P Q (rest (closedData q))

theorem byRanks (q : AIG.Frame.Done d is gs z) :
    letI := q.eq
    Layout (closedData q) (Bosboom.collapsed q.net q.mark (AIG.Frame.anchor z)) true a →
    a.Verified (s:Int) P Q → a.Ranks P Q (rest (closedData q)) → Blue q a s := by
  intro layout ok ranks
  exact ⟨layout,ok,ok.fibers_of_ranks ranks⟩

theorem close_guard (l : AIG.Layers d) (e : Enum (Option I)) (t : Enum (Option G))
    (q : AIG.Frame.Done (Guard.circuit d) e t none) (blue : Blue q a s) :
    Bounded (closedSpan q 0 s) (∃ x, eval l x=true) :=
  @bounded_bare s a I G q.T _ _ q.eq d e t q.net q.mark l q.plan blue.1 blue.2.1 blue.2.2

theorem close_signal (l : AIG.Layers d) (e : Enum (Option I)) (t : Enum (Option G))
    (q : AIG.Frame.Done (Guard.circuit d) e t none) (blue : Blue q a s)
    (pick : Fin m → I) (one : Marked.Injective pick) (seed : SwitchCost.Bits m) :
    Bounded (closedSpan q m s) (extendsSat l pick seed) :=
  @bounded m s a I G q.T _ _ q.eq d e t q.net q.mark l q.plan pick one seed
    blue.1 blue.2.1 blue.2.2

def proposal (d : Circuit I G) (is : Enum I) (gs : Enum G) :=
  AIG.Frame.braid (Guard.circuit d) (option is) (option gs) none

-- q 仅由电路和编号给出。蓝图 Blue 是上游片阵的几何证据。
theorem automatic (l : AIG.Layers d) (blue : Blue (proposal d is gs) a s) :
    let n := closedSpan (proposal d is gs) 0 s
    n≤16000000*(wireBound (option is) (option gs)*(s+1)) ∧
    Bounded n (∃ x, eval l x=true) := by
  refine ⟨?_,close_guard l _ _ _ blue⟩
  have h := braid_bound (Guard.circuit d) (option is) (option gs) none 0 s
  simpa only [Nat.zero_add,Nat.one_mul] using h

theorem signal (l : AIG.Layers d) (blue : Blue (proposal d is gs) a s)
    (pick : Fin m → I) (one : Marked.Injective pick) (seed : SwitchCost.Bits m) :
    let n := closedSpan (proposal d is gs) m s
    n≤16000000*((m+1)*wireBound (option is) (option gs)*(s+1)) ∧
    Bounded n (extendsSat l pick seed) :=
  ⟨braid_bound (Guard.circuit d) (option is) (option gs) none m s,
    close_signal l _ _ _ blue pick one seed⟩

#print axioms byRanks
#print axioms close_guard
#print axioms automatic
#print axioms signal
end TileNet.Frame
