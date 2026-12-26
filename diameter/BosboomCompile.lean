-- SPDX-License-Identifier: MIT
-- 正恰一真公式 → 任意合法布线程序 → 实际三次图 → 全可碎四度图 → 拆根接入序列。
-- 可执行正向 buildProof 及反向 extractAssignment。整个组合层只需要 Init。
import BosboomOrder
namespace Bosboom
open ArcNet DirectedTRVB Junction Main Node

variable {X C B I : Type} [DecidableEq B] {F : Formula X C} {cs : Enum C}
    {o : Order X C} {f : Network B} {φ : Node X C → B}

abbrev Realized (o : Order X C) (F : Formula X C) (cs : Enum C)
    (f : Network B) (φ : Node X C → B) :=
  Plan (base o) (constraints F cs) f [] φ

def source (φ : Node X C → B) (v : X) := φ (main (var v))

abbrev Nonroot (φ : Node X C → B) (z : X) := Other (source φ z)

def portIso (φ : Node X C → B) (z : X) := rootIso (source φ z)

def collapsed (f : Network B) (φ : Node X C → B) (z : X) :
    Digraph (Nonroot φ z) := direct ((portIso φ z).relabel f)

def outArc (φ : Node X C → B) (z v : X) : Edge (Nonroot φ z) :=
  ((portIso φ z).to (source φ v),false)

theorem z_outer (φ : Node X C → B) (z : X) :
    outArc φ z z = outer false := by
  simp [outArc,outer,portIso,at_root]

theorem inject_sources (p : Realized o F cs f φ) (z : X) :
    Marked.Injective (fun x => (outArc φ z x).1) := by
  intro x y h
  have eq : (portIso φ z).to (source φ x) = (portIso φ z).to (source φ y) := h
  have prev := congrArg (portIso φ z).undo eq
  rw [(portIso φ z).left,(portIso φ z).left] at prev
  exact Main.var.inj (Node.main.inj (p.one_to_one prev))

theorem off_root (p : Realized o F cs f φ) {x z : X} (ne : x ≠ z) :
    (outArc φ z x).1 ≠ none := by
  intro h
  have eq : (outArc φ z x).1 = (outArc φ z z).1 := by rw [z_outer]; exact h
  exact ne (inject_sources p z eq)

def realizedK (p : Realized o F cs f φ) (z : X) (x : X → Bool) :=
  (portIso φ z).push (p.fill (choice F x))

theorem forward_net (p : Realized o F cs f φ) (z : X) {x : X → Bool}
    (sat : Sat F x) :
    Orbit (collapsed f φ z) (realizedK p z x) ∧
      ∀ v, realizedK p z x (outArc φ z v) = !(x v) := by
  obtain ⟨h,ok⟩ := completeness o cs sat
  have full := (p.forward h ok).1
  refine ⟨orbit_iff.mp ((portIso φ z).pushed full),?_⟩
  intro v
  let a : Marked.Arc (Node X C) := (main (var v),false)
  have eq : outArc φ z v = (portIso φ z).edge (mapArc φ a) := rfl
  rw [eq,realizedK,Iso.push,Iso.leftEdge]
  change Plan.project φ (p.fill (choice F x)) a = _
  rw [p.preserved]
  change (false == x v) = !(x v)
  cases x v <;> rfl

def extractAssignment (φ : Node X C → B) (z : X)
    (k : Edge (Nonroot φ z) → Bool) (v : X) := !(k (outArc φ z v))

theorem backward_net (p : Realized o F cs f φ) (z : X)
    {k : Edge (Nonroot φ z) → Bool} (h : Orbit (collapsed f φ z) k) :
    Sat F (extractAssignment φ z k) := by
  have full := (portIso φ z).pulled (g := f) (orbit_iff.mpr h)
  obtain ⟨hh,ok⟩ := p.backward full (by intro a ha; contradiction)
  have sat := soundness hh ok
  let q := Plan.project φ (fun e => k ((portIso φ z).edge e))
  have eq : decode q = extractAssignment φ z k := by
    funext v
    have diff : q (main (var v),false) ≠ q (main (var v),true) := hh.out _
    change q (main (var v),true) = !(q (main (var v),false))
    cases ha : q (main (var v),false) <;> cases hb : q (main (var v),true) <;>
      simp [ha,hb] at diff ⊢
  exact eq ▸ sat

def labels (xs : Enum X) (p : Realized o F cs f φ) (z : X) :=
  others (source φ z) (p.vertices (vertices xs cs))

def graph (xs : Enum X) (p : Realized o F cs f φ) (z : X) (cost : Nat → Nat) :=
  net (labels xs p z) (collapsed f φ z) false cost

def buildProof (xs : Enum X) (p : Realized o F cs f φ) (z : X)
    (cost : Nat → Nat) (x : X → Bool) :=
  build (labels xs p z) (collapsed f φ z) false (x z) cost (Cubic.insert (realizedK p z x))

def fromTree (xs : Enum X) (p : Realized o F cs f φ) (z : X) (vs : List Nat) :=
  extractAssignment φ z (readArcs (labels xs p z) vs)

theorem buildProof_ok (xs : Enum X) (p : Realized o F cs f φ) (z : X)
    (cost : Nat → Nat) {x : X → Bool} (sat : Sat F x) :
    let vs := buildProof xs p z cost x
    let l := labels xs p z
    Tree (graph xs p z cost) (remaining l (x z)) vs ∧ vs.length = count l ∧
      fromTree xs p z vs = x ∧ Selected l (outArc φ z) x vs := by
  obtain ⟨hk,vals⟩ := forward_net p z sat
  have root := vals z
  rw [z_outer] at root
  obtain ⟨tr,len,mem,_⟩ := build_correct (labels xs p z) (collapsed f φ z)
    false (x z) cost (Cubic.restore hk) root
  refine ⟨tr,len,?_,?_⟩
  · funext v
    let a := outArc φ z v
    let vs := buildProof xs p z cost x
    have eq : readArcs (labels xs p z) vs a = true ↔ realizedK p z x a = true :=
      (read_iff _ vs a).symm.trans (mem (.arc a))
    have h : realizedK p z x a = !(x v) := vals v
    rw [h] at eq
    change (!(readArcs (labels xs p z) vs a)) = x v
    cases r : readArcs (labels xs p z) vs a <;> cases t : x v <;> simp [r,t] at eq ⊢
  · intro j s
    exact (mem _).trans (pins_value hk.1 _ _ vals j s)

theorem fromTree_ok (xs : Enum X) (p : Realized o F cs f φ) (z : X)
    {cost : Nat → Nat} {i : Bool} {vs : List Nat}
    (tr : Tree (graph xs p z cost) (remaining (labels xs p z) i) vs) :
    let x := fromTree xs p z vs
    Sat F x ∧ x z = i ∧ Selected (labels xs p z) (outArc φ z) x vs ∧
    vs.length = count (labels xs p z) := by
  obtain ⟨hk,hz,len,_⟩ := DirectedTRVB.reverse tr
  refine ⟨backward_net p z hk,?_,read_together tr _,len⟩
  simp [fromTree,extractAssignment,z_outer,hz]

theorem projection (xs : Enum X) (p : Realized o F cs f φ) (z : X)
    (cost : Nat → Nat) (i : Bool) (m : I → X) (u : I → Bool) :
    (∃ x, Sat F x ∧ x z = i ∧ ∀ j, x (m j) = u j) ↔
    ∃ vs, Tree (graph xs p z cost) (remaining (labels xs p z) i) vs ∧
      vs.length = count (labels xs p z) ∧
      Selected (labels xs p z) (fun j => outArc φ z (m j)) u vs := by
  constructor
  · rintro ⟨x,sat,rfl,val⟩
    obtain ⟨tr,len,_,sel⟩ := buildProof_ok xs p z cost sat
    refine ⟨_,tr,len,?_⟩
    intro j s
    rw [←val]
    exact sel (m j) s
  · rintro ⟨vs,tr,_,sel⟩
    obtain ⟨sat,hz,labels,_⟩ := fromTree_ok xs p z tr
    refine ⟨_,sat,hz,?_⟩
    intro j
    exact (sel j _).mp ((labels (m j) _).mpr rfl)

theorem distinct_tags (xs : Enum X) (p : Realized o F cs f φ) (z : X)
    {m : I → X} (inj : Marked.Injective m) :
    Marked.Injective (tagged (labels xs p z) (fun j => outArc φ z (m j))) ∧
    Marked.Injective (tagPipe (labels xs p z) (fun j => outArc φ z (m j))) := by
  have src : Marked.Injective (fun j => (outArc φ z (m j)).1) :=
    fun {_ _} h => inj (inject_sources p z h)
  exact ⟨pin_ids _ src,pipe_ids _ src⟩

end Bosboom

