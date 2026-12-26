-- SPDX-License-Identifier: MIT
import GridEmit
import TileMemo

/-! 逐格实际写出指定见证的滑步。重标记沿用同一工厂，不改变任何普通管。 -/
namespace Grid
open TileCharge Physical SwitchCost PuzzleLogic Upper.Forge TileNet.Frame

namespace Family
variable {m n : Nat} {k : Kit} {w : Wires m} {β : Pos n}
    (a : Family w k n)

def printWalk (z : Bits m) (i : Bool) (vs : List Nat) (β : Pos n) :=
  (a.machine z i vs).emit (a.root z) i vs β

theorem printWalk_ok (names : Named k) (read : Readable k (w.tags a.seed))
    (home : emb β=corner0) (bias : k.bias=0) (z : Bits m)
    {i : Bool} {vs : List Nat} {q : Bits m}
    (tree : Junction.Tree k.g (k.plan.remaining i) vs) (letters : w.Reads vs q) :
    let qs := a.printWalk z i vs β
    Walk β (a.input β z) β qs id β ∧ qs.length=a.K+2*distance z q ∧
      BothEnds β qs i ∧ sideStep (!i) ∉ (β::qs).map emb := by
  have tr : Junction.Tree (a.root z).g ((a.root z).remaining i) vs := by
    change Junction.Tree (a.kit z).g ((a.kit z).plan.remaining i) vs
    rw [a.graph,a.remaining]
    exact tree
  have drawn := a.static_route names (Readable.alternating a.slots read) z tree
  obtain ⟨walk,len,ends,avoid⟩ :=
    Upper.Network.Dual.emit_ok (a.static home z) (a.cover z) tr drawn
  exact ⟨walk,len.trans (a.exact_price bias z i letters),ends,avoid⟩

end Family

namespace Braid
open DirectedTRVB AIG TileNet
variable {m : Nat} {I G : Type} [DecidableEq I] [DecidableEq G]
    {d : Circuit I G} {is : Enum I} {gs : Enum G} {u : I}
    (b : AIG.Frame.Blueprint d is gs u) (pick : Fin m → I) (one : _root_.Marked.Injective pick)

def path (l : Layers d) (z : Bits m) (x : I → Bool) :=
  letI := b.q.eq
  ((install b pick one).printWalk z (x u) (_root_.TileNet.Memo.tree l b.q.plan x) (Site.home b m)).map turn

theorem path_ok (l : Layers d) (z q : Bits m) (x : I → Bool) (ok : AIGModel l pick q x) :
    let p := emit b pick one
    let qs := path b pick one l z x
    Walk p.blank (p.board z) p.blank qs id p.blank ∧ qs.length=p.base+2*distance z q ∧
      OnlySide p.blank qs (x u) := by
  letI := b.q.eq
  let a := install b pick one
  have c := Site.checks b pick one (zeros m) (Nat.zero_le 1)
  obtain ⟨⟨tr,_⟩,_,lab⟩ := AIG.Frame.forward l b.q.plan ok.1
  have code := read_input b.q.plan pick one lab
  have eq : (fun j => x (pick j))=q := funext ok.2
  rw [eq] at code
  have names := c.2.1
  have read : Readable (Site.raw b pick one (zeros m) 0) ((Site.wiring b pick one).tags a.seed) :=
    c.2.2.2
  obtain ⟨walk,len,ends,avoid⟩ := a.printWalk_ok names read (Site.at_corner b m) rfl z
    (i:=x u) tr code
  simp only [path,_root_.TileNet.Memo.tree_eq]
  refine ⟨turn_solve walk,by simpa only [List.length_map] using len,?_⟩
  let qs := a.printWalk z (x u) (AIG.Frame.build l b.q.plan x) (Site.home b m)
  change OnlySide (turn (Site.home b m)) (qs.map turn) (x u)
  rw [OnlySide,turn_twice,List.map_map,
    show turn ∘ (@turn (Site.width b m))=id by funext v; exact turn_twice v,List.map_id]
  exact ⟨ends,avoid⟩
end Braid



variable {m r : Nat}

/-- 编译普通公式的显式移动序列。 -/
def write (f : Statement m (Fin r)) (z q : Bits m) (x : Bits r) :=
  Braid.path (draw f) (rawPin r) (raw_distinct r) (rawLogic f).schedule z (rawInput false q x)

theorem write_ok (f : Statement m (Fin r)) (z q : Bits m) (x : Bits r) (ok : Holds f q x) :
    let p := compile f
    let qs := write f z q x
    Walk p.blank (p.board z) p.blank qs id p.blank ∧ qs.length=p.base+2*distance z q ∧
      OnlySide p.blank qs false :=
  Braid.path_ok (draw f) (rawPin r) (raw_distinct r) (rawLogic f).schedule z q _
    ((rawChange f).good q x ok)

/-- 方向参与公式时，把选定方向本身也传给发射器。 -/
def directPath (f : Form (PuzzleLogic.Raw m r)) (z q : Bits m) (x : Bool × Bits r) :=
  Braid.path (route f) (rawPin r) (raw_distinct r) (control f).schedule z (rawInput x.1 q x.2)

theorem directPath_ok (f : Form (PuzzleLogic.Raw m r)) (z q : Bits m)
    (x : Bool × Bits r) (ok : Directed f q x) :
    let p := direct f
    let qs := directPath f z q x
    Walk p.blank (p.board z) p.blank qs id p.blank ∧ qs.length=p.base+2*distance z q ∧
      OnlySide p.blank qs x.1 :=
  Braid.path_ok (route f) (rawPin r) (raw_distinct r) (control f).schedule z q _
    ((directChange f).good q x ok)

/-- 固定保底位为真，不读取原公式是否可满足。 -/
def reference (f : Form (Fin r)) := write (singletonForm f) zero1 one1 (zeros r)

theorem reference_ok (f : Form (Fin r)) :
    let p := compile (singletonForm f)
    let w := reference f
    p.rule.valid (p.board zero1) w ∧ w.length=p.base+2 ∧ OnlySide p.blank w false ∧
    (Within p.rule (p.board zero1) p.base ↔ ∃ x, sat f x) ∧
    (Optimal p.rule (p.board zero1) w ↔ ¬∃ x, sat f x) ∧
    ((∃ v, p.rule.valid (p.board zero1) v ∧ v.length<w.length) ↔ ∃ x, sat f x) ∧
    (Exact p.rule (p.board zero1) (w.length-2) ∨ Exact p.rule (p.board zero1) w.length) := by
  obtain ⟨walk,len,dir⟩ := write_ok (singletonForm f) zero1 one1 (zeros r)
    ((singleton_eval f _ _).mpr (Or.inl rfl))
  let p := compile (singletonForm f)
  have valid : p.rule.valid (p.board zero1) (reference f) := ⟨_,walk⟩
  have eq : (reference f).length=p.base+2 := len
  have base := Embed.change (compile_ok (singletonForm f)).2.2
    (Change.same (fun q y => (singleton_eval f q y).symm))
  have e := base.ordinary ⟨one1,zeros r,Or.inl rfl⟩
  have aux (p' : Panel 1) (w' : List (Pos p'.side))
      (e' : Embed p'.rule (single (sat f)) p'.base p'.board)
      (v' : p'.rule.valid (p'.board zero1) w') (l' : w'.length=p'.base+2) :
      (Optimal p'.rule (p'.board zero1) w' ↔ ¬∃ x, sat f x) ∧
      ((∃ v, p'.rule.valid (p'.board zero1) v ∧ v.length<w'.length) ↔ ∃ x, sat f x) ∧
      (Exact p'.rule (p'.board zero1) (w'.length-2) ∨ Exact p'.rule (p'.board zero1) w'.length) :=
    oneOptimal e' (zeros r) (w:=w') v' l'
  exact ⟨valid,eq,dir,oneThreshold e (zeros r),aux p (reference f) e valid eq⟩

#print axioms write_ok
#print axioms directPath_ok
#print axioms reference_ok



end Grid
