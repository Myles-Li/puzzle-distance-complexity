-- SPDX-License-Identifier: MIT
-- 从 AIG 方片布局到真实有限盘。所有方向、空格、阈值和每条见证的总步数均由定理给出。
import TileFrame
import Commission
namespace TileNet.Frame
open AIG DirectedTRVB Upper.Forge Physical
variable {I G B : Type} [DecidableEq I] [DecidableEq G] [DecidableEq B]
    {d : Circuit I G} {is : Enum I} {gs : Enum G} {f : ArcNet.Network B}
    {φ : Vertex I G → B} {z : I} {a : Tiles.Map} {s m bias n : Nat}

-- 输入盘参数。几何制造存在性见 print，证明中无需从外部接收材料表。
structure Printed (p : AIG.Frame.Program d is gs z f φ) (pick : Fin m → I)
    (one : Marked.Injective pick) (bias : Nat) (seed : SwitchCost.Bits m) (a : Tiles.Map)
    (n : Nat) where
  bank : Nat → Grid.Parts
  plan : Spec (input p pick one bias seed a bank) n
  slots : Grid.Marked (input p pick one bias seed a bank) ((marks p pick one).wires.tags seed)
  placed : (input p pick one bias seed a bank).Ready n
  stock : Grid.Furnished (input p pick one bias seed a bank)

theorem print (p : AIG.Frame.Program d is gs z f φ) (pick : Fin m → I)
    (one : Marked.Injective pick) (seed : SwitchCost.Bits m)
    (layout : Layout (AIG.Frame.data p) (Diagram p) true a)
    (localOK : a.Verified (s:Int) P Q) (fib : a.Fibers P Q (rest (AIG.Frame.data p)))
    (low : bias≤1) :
    Nonempty (Printed p pick one bias seed a (span (AIG.Frame.data p) m s)) := by
  obtain ⟨spec,names,marked,alternating⟩ := assemble p pick one seed (fun _ => [])
    layout localOK fib low
  obtain ⟨factory⟩ := factory_available spec
  exact ⟨⟨factory.bank none,factory.spec spec,⟨marked.code,marked.ends⟩,
    factory.ready spec,factory.furnished spec names (Readable.alternating marked alternating)⟩⟩

namespace Printed
variable {p : AIG.Frame.Program d is gs z f φ} {pick : Fin m → I}
    {one : Marked.Injective pick} {seed : SwitchCost.Bits m}
    (h : Printed p pick one bias seed a n)

def kit := input p pick one bias seed a h.bank
def board (β : Pos n) := h.kit.raw.paint β
def price (x : I → Bool) :=
  Grid.rawCost h.kit (x z) (SwitchCost.distance seed (fun j => x (pick j)))

theorem cost_parts (x : I → Bool) :
    h.price x = Grid.rawCost h.kit false 0 +
      2*((if x z then bias else 0) + SwitchCost.distance seed (fun j => x (pick j))) := by
  have eq : h.kit.plan.bias=bias := rfl
  simp only [price,Grid.rawCost,RootPlan.tip,eq,Bool.false_eq_true,if_false]
  omega

theorem tree (l : AIG.Layers d) {vs : List Nat} {i : Bool}
    (tr : Junction.Tree h.kit.g (h.kit.plan.remaining i) vs) :
    let x := (AIG.Frame.packed p).decode vs
    eval l x=true ∧ x z=i ∧ h.kit.plan.cost i vs=h.price x := by
  obtain ⟨sat,root,fee⟩ := tree_price p pick one seed h.bank l h.slots h.placed (i:=i) tr
  refine ⟨sat,root,?_⟩
  rw [price,root]
  exact fee

variable {β : Pos n}
theorem encode (l : AIG.Layers d) (home : emb β=corner0) {x : I → Bool}
    (sat : eval l x=true) :
    ∃ qs, Walk β (h.board β) β qs id β ∧ qs.length=h.price x ∧ BothEnds β qs (x z) := by
  obtain ⟨⟨tr,_⟩,_,lab⟩ := AIG.Frame.forward l p sat
  obtain ⟨_,assembly⟩ := h.stock (x z) (AIG.Frame.build l p x) tr
  obtain ⟨qs,walk,len,ends⟩ := assembly.solve h.placed h.plan home tr
  exact ⟨qs,walk,len.trans (h.slots.cost h.placed (read_input p pick one lab) (x z)),ends⟩

theorem decode (l : AIG.Layers d) (home : emb β=corner0) {qs : List (Pos n)}
    (walk : Walk β (h.board β) β qs id β) (small : qs.length≤h.kit.plan.limit) :
    ∃ x, eval l x=true ∧ h.price x≤qs.length ∧
      (h.price x=qs.length → sideStep (!(x z)) ∉ (β::qs).map emb) := by
  obtain ⟨i,vs,tr,_,low,away⟩ := walk.root_lower (h.placed.static home) small
  obtain ⟨sat,root,fee⟩ := h.tree l (i:=i) tr
  exact ⟨_,sat,fee ▸ low,fun e => by rw [root]; exact away (fee.trans e)⟩

theorem threshold (l : AIG.Layers d) (home : emb β=corner0) (k : Nat)
    (small : k≤h.kit.plan.limit) :
    (∃ qs, Walk β (h.board β) β qs id β ∧ qs.length≤k) ↔
      ∃ x, eval l x=true ∧ h.price x≤k := by
  constructor
  · rintro ⟨qs,walk,len⟩
    obtain ⟨x,sat,fee,_⟩ := h.decode l home walk (Nat.le_trans len small)
    exact ⟨x,sat,Nat.le_trans fee len⟩
  rintro ⟨x,sat,fee⟩
  obtain ⟨qs,walk,len,_⟩ := h.encode l home sat
  exact ⟨qs,walk,by rw [len]; exact fee⟩

end Printed
#print axioms print
#print axioms Printed.encode
#print axioms Printed.decode
#print axioms Printed.threshold
end TileNet.Frame
