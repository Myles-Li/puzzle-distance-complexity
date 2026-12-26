-- SPDX-License-Identifier: MIT
-- 从公共 Blueprint、输入位和偏置生成微块表、初盘和真实移动表。逐层表在整条选树程序开始时构造一次。
import TileReader
import TileMemo
import TileScale
import SurveyCode
namespace TileNet.Frame.Site
open AIG DirectedTRVB Upper.Forge Physical
variable {I G : Type} [DecidableEq I] [DecidableEq G] {d : Circuit I G}
    {ii : Enum I} {gg : Enum G} {z : I} {m bias : Nat}
    (b : AIG.Frame.Blueprint d ii gg z) (pick : Fin m → I) (one : Marked.Injective pick)
    (seed : SwitchCost.Bits m) (low : bias≤1)

def home (b : AIG.Frame.Blueprint d ii gg z) (m : Nat) : Pos (width b m) :=
  origin b.names m (wide d ii gg z)

theorem at_corner (m : Nat) : emb (home b m)=corner0 := rfl

def raw (bias : Nat) :=
  letI := b.q.eq
  input b.q.plan pick one bias seed (map b) (fun _ => [])

def wiring :=
  letI := b.q.eq
  (marks b.q.plan pick one).wires

theorem checks (low : bias≤1) :
    Ready (raw b pick one seed bias) (width b m) ((wiring b pick one).tags seed) :=
  ready b pick one seed (fun _ => []) low

def factory (low : bias≤1) : Factory (raw b pick one seed bias) :=
  let h := checks b pick one seed low
  install _ _ (read b) h.1 h.2.1 (fun _ _ _ => correct b)

def verified (low : bias≤1) :
    letI := b.q.eq
    Printed b.q.plan pick one bias seed (map b) (width b m) :=
  letI := b.q.eq
  let a := factory b pick one seed low
  let h := checks b pick one seed low
  ⟨a.bank none,a.spec h.1,⟨h.2.2.1.code,h.2.2.1.ends⟩,a.ready h.1,
    a.furnished h.1 h.2.1 (Readable.alternating h.2.2.1 h.2.2.2)⟩

def start (low : bias≤1) : Board (width b m) :=
  (factory b pick one seed low).kit.raw.paint (home b m)

def route (low : bias≤1) (l : Layers d) (x : I → Bool) : List (Pos (width b m)) :=
  letI := b.q.eq
  (factory b pick one seed low).emit (x z) (Memo.tree l b.q.plan x) (home b m)

theorem route_ok (low : bias≤1) (l : Layers d) (x : I → Bool) (ok : eval l x=true) :
    letI := b.q.eq
    let w := route b pick one seed low l x
    let β := home b m
    Walk β (start b pick one seed low) β w id β ∧
    w.length=(verified b pick one seed low).price x ∧
    BothEnds β w (x z) ∧ sideStep (!(x z)) ∉ (β::w).map emb := by
  letI := b.q.eq
  let a := factory b pick one seed low
  let h := verified b pick one seed low
  obtain ⟨spec,names,slots,readable⟩ := checks b pick one seed low
  obtain ⟨⟨tree,_⟩,_,labels⟩ := AIG.Frame.forward l b.q.plan ok
  obtain ⟨walk,len,ends,avoid⟩ := a.emitted spec names (Readable.alternating slots readable)
    (at_corner b m) (i:=x z) tree
  simp only [route,Memo.tree_eq]
  exact ⟨walk,len.trans (h.slots.cost h.placed (read_input b.q.plan pick one labels) _),
    ends,avoid⟩

#print axioms factory
#print axioms route
#print axioms route_ok
end TileNet.Frame.Site
