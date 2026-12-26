-- SPDX-License-Identifier: MIT
-- 根取负文字的 AIG.Frame 直接接入 b=true。任意一列互异输入都可被标记，包括选根输入本身。
import TileMerge
import RibbonRoot
namespace TileNet.Frame
open AIG DirectedTRVB Upper.Forge
variable {I G B : Type} [DecidableEq I] [DecidableEq G] [DecidableEq B]
    {d : Circuit I G} {is : Enum I} {gs : Enum G} {f : ArcNet.Network B}
    {φ : Vertex I G → B} {z : I} {a : Tiles.Map} {s m bias : Nat}

abbrev Diagram (_p : AIG.Frame.Program d is gs z f φ) :=
  Bosboom.collapsed f φ (AIG.Frame.anchor z)

def marks (p : AIG.Frame.Program d is gs z f φ)
    (pick : Fin m → I) (one : Marked.Injective pick) : Marking (AIG.Frame.data p) m := by
  have h := AIG.Frame.mark_properties p
  have inj : Marked.Injective (AIG.Frame.packed p).pipe := h.2.2.2.2.1
  exact ⟨fun j => AIG.Frame.slots φ z (pick j),fun {_ _} eq => one (inj eq),
    fun j => h.2.2.2.2.2 (pick j)⟩

variable (p : AIG.Frame.Program d is gs z f φ)
    (pick : Fin m → I) (one : Marked.Injective pick)
    (seed : SwitchCost.Bits m) (bank : Nat → Grid.Parts)

def input (p : AIG.Frame.Program d is gs z f φ)
    (pick : Fin m → I) (one : Marked.Injective pick) (bias : Nat)
    (seed : SwitchCost.Bits m) (a : Tiles.Map) (bank : Nat → Grid.Parts) :=
  (marks p pick one).kit (Diagram p) true bias seed a bank

theorem assemble (layout : Layout (AIG.Frame.data p) (Diagram p) true a)
    (localOK : a.Verified (s:Int) P Q) (fib : a.Fibers P Q (rest (AIG.Frame.data p)))
    (low : bias≤1) :
    Ready (input p pick one bias seed a bank) (span (AIG.Frame.data p) m s)
      ((marks p pick one).wires.tags seed) :=
  (marks p pick one).build layout localOK fib low seed bank

theorem read_input {vs : List Nat} {x : I → Bool}
    (lab : (AIG.Frame.packed p).Labels vs x) :
    (marks p pick one).wires.Reads vs (fun j => x (pick j)) :=
  (marks p pick one).selected_iff.mp (fun j t => lab (pick j) t)

theorem read_unique {w : Grid.Wires m} {u v : SwitchCost.Bits m} {vs : List Nat}
    (h : w.Reads vs u) (g : w.Reads vs v) : u=v := by
  funext j
  have t := (h j).1.symm.trans (g j).1
  cases x : u j <;> cases y : v j <;> simp [x,y] at t ⊢

-- 在未填微块的装配参数上，完整表达布尔电路的所有可见输出模式。
theorem patterns (l : AIG.Layers d) (bias : Nat) (a : Tiles.Map) (i : Bool)
    (y : SwitchCost.Bits m) :
    let r := input p pick one bias seed a bank
    (∃ x, eval l x=true ∧ x z=i ∧ ∀ j, x (pick j)=y j) ↔
      ∃ vs, Junction.Tree r.g (r.plan.remaining i) vs ∧
        vs.length=r.t ∧ (marks p pick one).wires.Reads vs y := by
  constructor
  · rintro ⟨x,sat,rfl,bits⟩
    obtain ⟨⟨tr,len⟩,_,lab⟩ := AIG.Frame.forward l p sat
    have eq : (fun j => x (pick j))=y := funext bits
    exact ⟨AIG.Frame.build l p x,tr,len,eq ▸ read_input p pick one lab⟩
  rintro ⟨vs,tr,_,rd⟩
  obtain ⟨sat,root,lab,_⟩ := AIG.Frame.backward l p (i:=i) tr
  have eq := read_unique (read_input p pick one lab) rd
  exact ⟨_,sat,root,fun j => congrFun eq j⟩

-- 精确计费需要后续真实材料表 Ready。仅有上面的粗格 Spec 时不作此推断。
theorem tree_price (l : AIG.Layers d) {i : Bool} {vs : List Nat} {n : Nat}
    (slots : Grid.Marked (input p pick one bias seed a bank)
      ((marks p pick one).wires.tags seed))
    (ready : (input p pick one bias seed a bank).Ready n)
    (tr : Junction.Tree (input p pick one bias seed a bank).g
      ((input p pick one bias seed a bank).plan.remaining i) vs) :
    let r := input p pick one bias seed a bank
    let x := (AIG.Frame.packed p).decode vs
    eval l x=true ∧ x z=i ∧
      r.plan.cost i vs = Grid.rawCost r i (SwitchCost.distance seed (fun j => x (pick j))) := by
  obtain ⟨sat,root,lab,_⟩ := AIG.Frame.backward l p (i:=i) tr
  exact ⟨sat,root,slots.cost ready (read_input p pick one lab) i⟩

#print axioms assemble
#print axioms patterns
#print axioms tree_price
end TileNet.Frame


