-- SPDX-License-Identifier: MIT
-- 去掉任意程序参数。给定电路、两份无重复编号和指定根，直接输出整数管号、交口号和恢复函数。
import Panels
namespace AIG
open ArcNet DirectedTRVB Junction

variable {I G : Type} [DecidableEq I] [DecidableEq G]

variable (d : Circuit I G) (is : Enum I) (gs : Enum G) (z : I)

abbrev Done := Plan.Done (Bosboom.base (layout is gs))
  (Bosboom.constraints (formula d) (constraints is gs))

def close (q : Done d is gs) : Panel I :=
  letI := q.eq
  packed d is gs z q.plan

def panel : Panel I := close d is gs z (braided d is gs)


theorem close_static (q : Done d is gs) :
    let a := close d is gs z q
    DirectedTRVB.Fields a.net Q P a.real ∧ distinct a.ids ∧
    a.ids.length = 3*a.count + 2 ∧
    Marked.Injective a.tag ∧ Marked.Injective a.pipe ∧
    (∀ j, j ≠ z → a.pipe j ∈ a.rest) ∧
    (∀ j v, a.pipe j ∈ a.net.legs v ↔ v = a.tag (j,false) ∨ v = a.tag (j,true)) := by
  letI := q.eq
  exact packed_static d is gs z q.plan

theorem static :
    let a := panel d is gs z
    DirectedTRVB.Fields a.net Q P a.real ∧ distinct a.ids ∧
    a.ids.length = 3*a.count + 2 ∧
    Marked.Injective a.tag ∧ Marked.Injective a.pipe ∧
    (∀ j, j ≠ z → a.pipe j ∈ a.rest) ∧
    (∀ j v, a.pipe j ∈ a.net.legs v ↔ v = a.tag (j,false) ∨ v = a.tag (j,true)) := close_static d is gs z (braided d is gs)

theorem close_size (q : Done d is gs) :
    (close d is gs z q).count + 3 = 4 * totalVertices q.plan := by
  letI := q.eq
  exact (exact_size q.plan z).2.1

theorem panel_size :
    let a := panel d is gs z
    let m := ports is gs
    let c := (crossings d is gs).length
    2*c + m ≤ m*m ∧ a.count + 3 =
      4 * (52 + 8*is.seq.length + 98*gs.seq.length + 4*m + 20*c) := by
  have sz := close_size d is gs z (braided d is gs)
  have bound := braided_size d is gs
  exact ⟨bound.1,sz.trans (congrArg (fun t => 4*t) bound.2.2.2)⟩

variable {d} (l : Layers d)

def buildClosed (q : Done d is gs) (x : I → Bool) : List Nat :=
  letI := q.eq
  witness l q.plan z (fun _ => 0) x

theorem close_forward (q : Done d is gs) {x : I → Bool} (ok : eval l x = true) :
    let a := close d is gs z q
    let ws := buildClosed is gs z l q x
    a.Accepts (x z) ws ∧ a.decode ws = x ∧ a.Labels ws x := by
  letI := q.eq
  exact witness_ok l q.plan z (fun _ => 0) ok

theorem close_backward (q : Done d is gs) {vs : List Nat} {i : Bool}
    (h : Tree (close d is gs z q).net ((close d is gs z q).remaining i) vs) :
    let a := close d is gs z q
    eval l (a.decode vs) = true ∧ a.decode vs z = i ∧ a.Labels vs (a.decode vs) ∧
      vs.length = a.count := by
  letI := q.eq
  exact recover l q.plan z (cost := fun _ => 0) (i := i) h

theorem close_automatic (q : Done d is gs) {J : Type} (i : Bool) (m : J → I) (u : J → Bool) :
    let a := close d is gs z q
    (∃ x, eval l x = true ∧ x z = i ∧ ∀ j, x (m j) = u j) ↔
      ∃ vs, a.Accepts i vs ∧ ∀ j s, a.tag (m j,s) ∈ vs ↔ s = u j := by
  letI := q.eq
  exact reduction l q.plan z (fun _ => 0) i m u

def buildPanel (x : I → Bool) := buildClosed is gs z l (braided d is gs) x

theorem forward {x : I → Bool} (ok : eval l x = true) :
    let a := panel d is gs z
    let ws := buildPanel is gs z l x
    a.Accepts (x z) ws ∧ a.decode ws = x ∧ a.Labels ws x :=
  close_forward is gs z l (braided d is gs) ok

theorem backward {vs : List Nat} {i : Bool}
    (h : Tree (panel d is gs z).net ((panel d is gs z).remaining i) vs) :
    let a := panel d is gs z
    eval l (a.decode vs) = true ∧ a.decode vs z = i ∧ a.Labels vs (a.decode vs) ∧
      vs.length = a.count :=
  close_backward is gs z l (braided d is gs) h

theorem automatic {J : Type} (i : Bool) (m : J → I) (u : J → Bool) :
    let a := panel d is gs z
    (∃ x, eval l x = true ∧ x z = i ∧ ∀ j, x (m j) = u j) ↔
      ∃ vs, a.Accepts i vs ∧ ∀ j s, a.tag (m j,s) ∈ vs ↔ s = u j :=
  close_automatic is gs z l (braided d is gs) i m u

theorem all_patterns {J : Type} (i : Bool) (m : J → I) :
    let a := panel d is gs z
    (∀ u : J → Bool, ∃ x, eval l x = true ∧ x z = i ∧ ∀ j, x (m j) = u j) ↔
      ∀ u : J → Bool, ∃ vs, a.Accepts i vs ∧ ∀ j s, a.tag (m j,s) ∈ vs ↔ s = u j :=
  ⟨fun h u => (automatic is gs z l i m u).mp (h u),
    fun h u => (automatic is gs z l i m u).mpr (h u)⟩

#print axioms static
#print axioms panel_size
#print axioms automatic
#print axioms all_patterns
end AIG

