-- SPDX-License-Identifier: MIT
-- 去掉任意程序参数。给定电路、两份无重复编号和指定根，直接输出整数管号、交口号和恢复函数。
import RibbonPorts
import Guard
namespace AIG
open ArcNet DirectedTRVB Junction

variable {I G : Type} [DecidableEq I] [DecidableEq G]

structure Panel (I : Type) where
  net : Junction.Net
  real : Nat → Prop
  rest : List Nat
  count : Nat
  tag : I × Bool → Nat
  pipe : I → Nat
  decode : List Nat → I → Bool

namespace Panel
def ids (a : Panel I) := P :: Q false :: Q true :: a.rest
def remaining (a : Panel I) (i : Bool) := Q (!i) :: a.rest
def Accepts (a : Panel I) (i : Bool) (vs : List Nat) :=
  Tree a.net (a.remaining i) vs ∧ vs.length = a.count
def Labels (a : Panel I) (vs : List Nat) (x : I → Bool) :=
  ∀ j s, a.tag (j,s) ∈ vs ↔ s = x j
end Panel

variable (d : Circuit I G) (is : Enum I) (gs : Enum G) (z : I)


variable {T : Type} [DecidableEq T]
def packed {f : Network T} {φ : Vertex I G → T} (p : Program d is gs f φ) : Panel I :=
  let e := idsOf p z
  { net := network p z (fun _ => 0)
    real := DirectedTRVB.real e
    rest := DirectedTRVB.rest e
    count := DirectedTRVB.count e
    tag := tagged e (markAt φ z)
    pipe := tagPipe e (markAt φ z)
    decode := decodeTree p z }

theorem pin_pair {W : Type} [DecidableEq W] (e : Enum W) (h : Digraph W)
    (m : I → Edge W) (j : I) (v : Nat) :
    tagPipe e m j ∈ (net e h false (fun _ => 0)).legs v ↔
      v = tagged e m (j,false) ∨ v = tagged e m (j,true) := by
  have h₂ := exactly_two e h false (fun _ => 0)
    (t := .direct (m j).1 true) (by simp [cut]) v
  change label e (.direct (m j).1 true) ∈ (net e h false (fun _ => 0)).legs v ↔
    v = tagged e m (j,false) ∨ v = tagged e m (j,true)
  rw [h₂]
  cases eq : m j with
  | mk w b =>
    cases b <;> simp [ends,port,tagged,Marked.pins,eq,Marked.partner,or_comm]

theorem packed_static {f : Network T} {φ : Vertex I G → T} (p : Program d is gs f φ) :
    let a := packed d is gs z p
    DirectedTRVB.Fields a.net Q P a.real ∧ distinct a.ids ∧
    a.ids.length = 3*a.count + 2 ∧
    Marked.Injective a.tag ∧ Marked.Injective a.pipe ∧
    (∀ j, j ≠ z → a.pipe j ∈ a.rest) ∧
    (∀ j v, a.pipe j ∈ a.net.legs v ↔ v = a.tag (j,false) ∨ v = a.tag (j,true)) := by
  let e := idsOf p z
  let h := Bosboom.collapsed f φ (raw z)
  let m := markAt φ z
  have src : Marked.Injective (fun j => (m j).1) :=
    fun {_ _} he => input_inj (Bosboom.inject_sources p (raw z) he)
  refine ⟨fields e h false,ids_clean e,ids_len e,pin_ids e src,pipe_ids e src,
    fun j ne => (active_pin e m j
      (Bosboom.off_root p (fun he => ne (input_inj he)))).1,?_⟩
  exact pin_pair e h m

end AIG

