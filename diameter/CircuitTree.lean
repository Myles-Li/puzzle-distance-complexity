-- SPDX-License-Identifier: MIT
-- 二输入与非网络与拆根关联树的合成定理。所有数据直接实例化 Junction.Tree。
import AIG
namespace AIG
open Bosboom ArcNet DirectedTRVB Junction

variable {I G B J : Type} [DecidableEq I] [DecidableEq G] [DecidableEq B]
    {d : Circuit I G} {f : Network B} {is : Enum I} {gs : Enum G}

abbrev Vertex (I G : Type) := Bosboom.Node (Signal I G) (Constraint I G)

def layout (is : Enum I) (gs : Enum G) : Order (Signal I G) (Constraint I G) :=
  Bosboom.order (signals is gs) (constraints is gs) first

abbrev Program (d : Circuit I G) (is : Enum I) (gs : Enum G)
    (f : Network B) (φ : Vertex I G → B) :=
  Realized (layout is gs) (formula d) (constraints is gs) f φ

def sequential (d : Circuit I G) (is : Enum I) (gs : Enum G) :=
  @Plan.sequential (Vertex I G) (@Bosboom.instDecidableEqNode
    (Signal I G) (Constraint I G) inferInstance inferInstance) (Bosboom.base (layout is gs))
    (Bosboom.constraints (formula d) (constraints is gs))

variable {φ : Vertex I G → B}

def idsOf (p : Program d is gs f φ) (z : I) :=
  Bosboom.labels (signals is gs) p (raw z)

def network (p : Program d is gs f φ) (z : I) (cost : Nat → Nat) :=
  Bosboom.graph (signals is gs) p (raw z) cost

def markAt (φ : Vertex I G → B) (z v : I) :=
  outArc φ (raw z) (raw v)

def witness (l : Layers d) (p : Program d is gs f φ) (z : I)
    (cost : Nat → Nat) (x : I → Bool) :=
  buildProof (signals is gs) p (raw z) cost (liftInputs l x)

def decodeTree (p : Program d is gs f φ) (z : I) (vs : List Nat) :=
  readInputs (fromTree (signals is gs) p (raw z) vs)

def model (p : Program d is gs f φ) (z : I) (cost : Nat → Nat)
    (i : Bool) (vs : List Nat) :=
  Tree (network p z cost) (remaining (idsOf p z) i) vs ∧ vs.length = count (idsOf p z)

theorem witness_ok (l : Layers d) (p : Program d is gs f φ) (z : I)
    (cost : Nat → Nat) {x : I → Bool} (h : eval l x = true) :
    let ws := witness l p z cost x
    model p z cost (x z) ws ∧ decodeTree p z ws = x ∧
      Selected (idsOf p z) (markAt φ z) x ws := by
  have h₁ := AIG.completeness l h
  obtain ⟨tr,len,back,sel⟩ :=
    buildProof_ok (signals is gs) p (raw z) cost h₁
  have exactInput (v : I) : liftInputs l x (raw v) = x v := congrFun (untouched l x) v
  rw [exactInput] at tr
  refine ⟨⟨tr,len⟩,(congrArg readInputs back).trans (untouched l x),?_⟩
  intro j s
  rw [←exactInput j]
  exact sel (raw j) s

theorem recover (l : Layers d) (p : Program d is gs f φ) (z : I)
    {cost : Nat → Nat} {i : Bool} {vs : List Nat}
    (tr : Tree (network p z cost) (remaining (idsOf p z) i) vs) :
    let x := decodeTree p z vs
    eval l x = true ∧ x z = i ∧ Selected (idsOf p z) (markAt φ z) x vs ∧
      vs.length = count (idsOf p z) := by
  obtain ⟨sat,hz,sel,len⟩ := fromTree_ok (signals is gs) p (raw z) tr
  exact ⟨AIG.soundness l sat,hz,fun j s => sel (raw j) s,len⟩

-- 整个电路只编译一次，可在同一个图上任意同时指定分支及若干输入。
theorem reduction (l : Layers d) (p : Program d is gs f φ) (z : I)
    (cost : Nat → Nat) (i : Bool) (m : J → I) (u : J → Bool) :
    (∃ x, eval l x = true ∧ x z = i ∧ ∀ j, x (m j) = u j) ↔
    ∃ vs, model p z cost i vs ∧
      Selected (idsOf p z) (fun j => markAt φ z (m j)) u vs := by
  constructor
  · rintro ⟨x,sat,rfl,values⟩
    obtain ⟨tree,_,sel⟩ := witness_ok l p z cost sat
    refine ⟨_,tree,?_⟩
    intro j s
    rw [←values]
    exact sel (m j) s
  · rintro ⟨vs,⟨tr,_⟩,sel⟩
    obtain ⟨sat,zv,all,_⟩ := recover l p z tr
    refine ⟨_,sat,zv,?_⟩
    intro j
    exact (sel j _).mp ((all (m j) _).mpr rfl)

theorem branch_only (l : Layers d) (p : Program d is gs f φ) (z : I)
    (cost : Nat → Nat) (i : Bool) :
    (∃ x, eval l x = true ∧ x z = i) ↔
    ∃ vs, Tree (network p z cost) (remaining (idsOf p z) i) vs ∧
      vs.length = count (idsOf p z) := by
  constructor
  · rintro ⟨x,sat,rfl⟩
    exact ⟨_,(witness_ok l p z cost sat).1⟩
  · rintro ⟨vs,tr,_⟩
    obtain ⟨sat,zv,_⟩ := recover l p z tr
    exact ⟨_,sat,zv⟩

theorem labels_ok (p : Program d is gs f φ) (z : I) (m : J → I)
    (inj : Marked.Injective m) (away : ∀ j, m j ≠ z) :
    let e := idsOf p z
    let sig := fun j => markAt φ z (m j)
    Marked.Injective (tagged e sig) ∧ Marked.Injective (tagPipe e sig) ∧
    (∀ j, tagPipe e sig j ∈ rest e ∧ tagPipe e sig j ≠ P ∧
      ∀ i, tagPipe e sig j ≠ Q i) := by
  let sig := fun j => markAt φ z (m j)
  have all : Marked.Injective (fun j => (sig j).1) :=
    fun {_ _} h => inj (input_inj (inject_sources p (raw z) h))
  exact ⟨pin_ids _ all,pipe_ids _ all,fun j => active_pin _ sig j
    (off_root p (fun h => away j (input_inj h)))⟩

theorem len_remove {T : Type} [DecidableEq T] (z : T) (e : Enum T) :
    (others z e).seq.length + 1 = e.seq.length := by
  have aux (l : List T) (h : Apart l) :
      (remove z l).length + (if z ∈ l then 1 else 0) = l.length := by
    induction l with
    | nil => simp [remove]
    | cons x l ih =>
      obtain ⟨hx,hl⟩ := h
      have len := ih hl
      by_cases eq : x = z
      · subst x
        simp [remove,hx] at len ⊢
        exact len
      · simp only [remove,dif_neg eq,List.length_cons,List.mem_cons,Ne.symm eq,false_or]
        omega
  simpa [others,e.every] using aux e.seq e.clean

def totalVertices (p : Program d is gs f φ) :=
  52 + 8 * is.seq.length + 98 * gs.seq.length + 4 * (p.ties + p.columns)

theorem exact_size (p : Program d is gs f φ) (z : I) :
    let e := idsOf p z
    e.seq.length + 1 = totalVertices p ∧ count e + 3 = 4 * totalVertices p ∧
    (ids e).length = 3 * count e + 2 ∧ distinct (ids e) := by
  let e := idsOf p z
  have formulas := AIG.sizes is gs
  have original := vertices_len (signals is gs) (constraints is gs)
  have plan := p.size (vertices (signals is gs) (constraints is gs))
  have out : e.seq.length + 1 = totalVertices p := by
    dsimp only [e,idsOf,Bosboom.labels,totalVertices]
    rw [len_remove,plan,original]
    omega
  exact ⟨out,by change count e + 3 = _; unfold count; omega,ids_len e,ids_clean e⟩

end AIG

