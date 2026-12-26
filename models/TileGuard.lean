-- SPDX-License-Identifier: MIT
-- 对保底电路 z∨d 的输出。任意互异被观测坐标可固定，空观测列就是普通不可满足性版本。
import TileBest
namespace TileNet.Frame
open AIG DirectedTRVB Physical SwitchCost
variable {I G B : Type} [DecidableEq I] [DecidableEq G] [DecidableEq B]
    {d : Circuit I G} {is : Enum (Option I)} {gs : Enum (Option G)} {f : ArcNet.Network B}
    {φ : Vertex (Option I) (Option G) → B} {a : Tiles.Map} {m n s : Nat}
    {pick : Fin m → I} {seed : Bits m}

theorem zero_iff (x y : Bits m) : distance x y=0 ↔ ∀ i, y i=x i := by
  constructor
  · intro h i
    have b : (miss x y i).toNat≤distance x y := below (fun j => (miss x y j).toNat) i
    rw [h] at b
    cases u : x i <;> cases v : y i <;> simp [miss,u,v] at b ⊢
  intro h
  simp [distance,SwitchCost.count,miss,h,total_zero]

def obs (pick : Fin m → I) (i : Fin m) := some (pick i)

theorem obs_one (one : Marked.Injective pick) : Marked.Injective (obs pick) :=
  fun {_ _} h => one (Option.some.inj h)

-- 独立于原电路是否可满足。任意公开输入可扩充为基准赋值。
theorem extending (one : Marked.Injective pick) (seed : Bits m) :
    ∃ x : I → Bool, ∀ j, x (pick j)=seed j := by
  let _ := Classical.propDecidable
  let x := fun i => if h : ∃ j, pick j=i then seed (Classical.choose h) else false
  refine ⟨x,?_⟩
  intro j
  have h : ∃ k, pick k=pick j := ⟨j,rfl⟩
  exact (dif_pos h).trans (congrArg seed (one (Classical.choose_spec h)))

variable {p : AIG.Frame.Program (Guard.circuit d) is gs none f φ}
    {one : Marked.Injective pick} (h : Printed p (obs pick) (obs_one one) 1 seed a n)
    {β : Pos n} (l : AIG.Layers d)

def extendsSat (l : AIG.Layers d) (pick : Fin m → I) (seed : Bits m) :=
  ∃ x, eval l x=true ∧ ∀ j, x (pick j)=seed j

theorem baseline (home : emb β=corner0) :
    ∃ qs, Walk β (h.board β) β qs id β ∧ qs.length=h.kit.plan.reference ∧
      BothEnds β qs true ∧ ProperGeodesics β (h.board β) qs := by
  obtain ⟨x,preset⟩ := extending one seed
  obtain ⟨qs,walk,len,ends⟩ := h.encode (Guard.layers l) home (Guard.easy l x)
  have len' : qs.length=h.kit.plan.reference := by
    have zero : distance seed (fun j => Guard.extend true x (obs pick j))=0 :=
      (zero_iff _ _).mpr preset
    rw [len,Printed.price,zero]
    change Grid.rawCost h.kit true 0=_
    have bias : h.kit.plan.bias=1 := rfl
    simp only [Grid.rawCost,RootPlan.reference,RootPlan.tip,bias,if_true]
    omega
  exact ⟨qs,walk,len',ends,BothEnds.reference_proper
    ends (h.placed.static home) rfl len'⟩

theorem saves (home : emb β=corner0) :
    (∃ qs, Walk β (h.board β) β qs id β ∧ qs.length<h.kit.plan.reference) ↔
      extendsSat l pick seed := by
  have cmp : Grid.rawCost h.kit false 0+2=h.kit.plan.reference := by
    simp only [Grid.rawCost,RootPlan.reference,RootPlan.tip,Bool.false_eq_true,if_false]
    omega
  constructor
  · rintro ⟨qs,walk,short⟩
    obtain ⟨x,sat,low,_⟩ := h.decode (Guard.layers l) home walk
      (Nat.le_trans (Nat.le_of_lt short) h.kit.plan.reference_ok)
    rw [Printed.cost_parts] at low
    have root : x none=false := by
      cases e : x none
      · rfl
      simp only [e,if_true] at low
      omega
    rw [Guard.evaluates,root] at sat
    have zero : distance seed (fun j => x (obs pick j))=0 := by
      simp only [root,Bool.false_eq_true,if_false] at low
      omega
    exact ⟨Guard.restrict x,sat,(zero_iff _ _).mp zero⟩
  rintro ⟨x,sat,preset⟩
  have ok : eval (Guard.layers l) (Guard.extend false x)=true := (Guard.evaluates l _).trans sat
  obtain ⟨qs,walk,len,_⟩ := h.encode (Guard.layers l) home ok
  have zero : distance seed (fun j => Guard.extend false x (obs pick j))=0 :=
    (zero_iff _ _).mpr preset
  refine ⟨qs,walk,?_⟩
  rw [len,Printed.cost_parts,zero]
  simp [Guard.extend]
  omega

#print axioms baseline
#print axioms saves
end TileNet.Frame
