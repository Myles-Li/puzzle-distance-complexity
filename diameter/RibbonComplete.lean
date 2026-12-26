-- SPDX-License-Identifier: MIT
-- 同一张已验证的整数正交图上，任意给定输入位和根位可同时读取。
-- 外部没有预先选择的 Plan，没有赋值存在性或几何存在性前提。
import RibbonReads
namespace AIG.Frame
open DirectedTRVB Bosboom Junction

variable {I G J : Type} [DecidableEq I] [DecidableEq G]
    {d : Circuit I G} {is : Enum I} {gs : Enum G} {z : I}

theorem all_ends {W : Type} [DecidableEq W] (e : Enum W) (h : Digraph W)
    (m : I → Edge W) (j : I) (v : Nat) :
    tagPipe e m j ∈ (net e h true (fun _ => 0)).legs v ↔
      v = tagged e m (j,false) ∨ v = tagged e m (j,true) := by
  have h₂ := exactly_two e h true (fun _ => 0)
    (t := .direct (m j).1 true) (by simp [cut]) v
  change label e (.direct (m j).1 true) ∈ (net e h true (fun _ => 0)).legs v ↔
    v = tagged e m (j,false) ∨ v = tagged e m (j,true)
  rw [h₂]
  cases eq : m j with
  | mk w b =>
    cases b <;> simp [DirectedTRVB.ends,port,tagged,Marked.pins,eq,Marked.partner,or_comm]

namespace Blueprint
variable (b : Blueprint d is gs z)
def panel : Panel I := letI := b.q.eq; AIG.Frame.packed b.q.plan
def witness (x : I → Bool) := letI := b.q.eq; witnessFast b.q.plan x

theorem forward (l : Layers d) {x : I → Bool} (h : eval l x = true) :
    let a := b.panel
    let ws := b.witness x
    a.Accepts (x z) ws ∧ a.decode ws = x ∧ a.Labels ws x := by
  letI := b.q.eq
  exact forward_fast l b.q.plan h

theorem recover (l : Layers d) {i : Bool} {vs : List Nat}
    (h : Tree b.panel.net (b.panel.remaining i) vs) :
    let a := b.panel
    eval l (a.decode vs) = true ∧ a.decode vs z = i ∧ a.Labels vs (a.decode vs) ∧
      vs.length = a.count := by
  letI := b.q.eq
  exact backward l b.q.plan h

theorem unique_marks :
    Marked.Injective b.panel.tag ∧ Marked.Injective b.panel.pipe ∧
      (∀ j, b.panel.pipe j ∈ b.panel.rest) := by
  letI := b.q.eq
  exact (mark_properties b.q.plan).2.2.2

theorem ends (j : I) (v : Nat) :
    b.panel.pipe j ∈ b.panel.net.legs v ↔
      v = b.panel.tag (j,false) ∨ v = b.panel.tag (j,true) := by
  letI := b.q.eq
  exact all_ends b.names b.graph (AIG.Frame.slots b.q.mark z) j v

theorem exact (l : Layers d) (i : Bool) (f : J → I) (a : J → Bool) :
    (∃ x, eval l x = true ∧ x z = i ∧ ∀ j, x (f j) = a j) ↔
    ∃ vs, Tree b.panel.net (b.panel.remaining i) vs ∧
      ∀ j t, b.panel.tag (f j,t) ∈ vs ↔ t = a j := by
  constructor
  · rintro ⟨x,h,rfl,fix⟩
    obtain ⟨tr,_,labels⟩ := b.forward l h
    exact ⟨b.witness x,tr.1,fun j t => (labels (f j) t).trans (by rw [fix])⟩
  rintro ⟨vs,tr,tags⟩
  obtain ⟨h,hz,labels,_⟩ := b.recover l tr
  refine ⟨b.panel.decode vs,h,hz,?_⟩
  intro j
  exact (tags j _).mp ((labels (f j) _).mpr rfl)

theorem count : b.panel.count + 3 = 4*(b.names.seq.length+1) := by
  change DirectedTRVB.count b.names + 3 = _
  unfold DirectedTRVB.count
  omega

end Blueprint

theorem circuit_tree (l : Layers d) (is : Enum I) (gs : Enum G) (z : I)
    (i : Bool) (f : J → I) (a : J → Bool) :
    let b := blueprint d is gs z
    (∃ x, eval l x = true ∧ x z = i ∧ ∀ j, x (f j) = a j) ↔
    ∃ vs, Tree b.panel.net (b.panel.remaining i) vs ∧
      ∀ j t, b.panel.tag (f j,t) ∈ vs ↔ t = a j :=
  (blueprint d is gs z).exact l i f a

end AIG.Frame
#print axioms AIG.Frame.circuit_tree
#print axioms AIG.Frame.Blueprint.ends
#print axioms AIG.Frame.Blueprint.forward
#print axioms AIG.Frame.Blueprint.recover
#print axioms AIG.Frame.Blueprint.unique_marks

