-- SPDX-License-Identifier: MIT
import GridPartition

/-!
论文的距离与方向接口。偏置 δ 与可见位可同时非零。
先处理同一工厂制作的全部印刷值，后在外层接入二元真值表公式。
-/
namespace Grid.Realization
open TileCharge Physical SwitchCost PuzzleLogic Upper.Forge TileNet.Frame
variable {m n : Nat} {k : Kit} {w : Wires m} {seed : Bits m} {β : Pos n}
    {Y Z : Type} {R : Bits m → Y → Prop} {S : Bits m → Z → Prop} {side : Y → Bool}
    {label : Z → Bool} {p : Panel m} {δ : Nat}

def price (K δ : Nat) (z q : Bits m) (i : Bool) :=
  K+2*((if i then δ else 0) + distance z q)

structure Ledger (p : Panel m) (δ : Nat) (R : Bits m → Y → Prop)
    (side : Y → Bool) : Prop where
  complete : Complete p
  small : p.base+2*(m+δ)≤2*(p.side*p.side)
  write : ∀ z q y, R q y → ∃ qs, p.rule.valid (p.board z) qs ∧
    qs.length=price p.base δ z q (side y) ∧ Starts qs (side y)
  read : ∀ z qs, p.rule.valid (p.board z) qs → qs.length≤p.base+2*(m+δ) →
    ∃ q y, R q y ∧ price p.base δ z q (side y)≤qs.length ∧
      (price p.base δ z q (side y)=qs.length → OnlySide p.blank qs (side y))

theorem rate (a : Family w k n) (z q : Bits m) (i : Bool) {vs : List Nat}
    (code : w.Reads vs q) : (a.root z).cost i vs=price a.K k.bias z q i := by
  rw [RootPlan.cost,a.hamming z code,← a.cost z,RootPlan.tip]
  have b : (a.root z).bias=k.bias := rfl
  rw [b,price,startCost]
  omega

theorem room (a : Family w k n) (width : m≤k.M) (z : Bits m) :
    a.K+2*(m+k.bias) ≤ (a.root z).limit := by
  have small : k.bias ≤ 1 := a.spec.bias
  have low : m ≤ (a.root z).M := width
  rw [←a.cost z,startCost,RootPlan.limit,RootPlan.allowance,RootPlan.depth,RootPlan.scale]
  omega

theorem within_area (a : Family w k n) (home : emb β=corner0) (width : m≤k.M) :
    a.K+2*(m+k.bias) ≤ 2*(n*n) := by
  have size := a.size_budget home width
  have small : k.bias ≤ 1 := a.spec.bias
  have pos : 0<n := Nat.lt_of_le_of_lt (Nat.zero_le _) β.1.isLt
  have bound : n≤n*n := Nat.le_mul_of_pos_right n pos
  omega

theorem prepared (a : Family w k n) (names : Named k)
    (read : Readable k (w.tags seed)) (home : emb β=corner0) (width : m≤k.M)
    (words : Describes w k R side) : Ledger (a.panel home) k.bias R side := by
  have legible := other_seed read a.seed
  have complete := a.complete home width
  refine ⟨complete,within_area a home width,?_,?_⟩
  · intro z q y yes
    obtain ⟨vs,tree,selected⟩ := (words (side y) q).mpr ⟨y,yes,rfl⟩
    obtain ⟨qs,path,len,u,head,_,at_u,first,_⟩ :=
      a.solve names (Readable.alternating a.slots legible) home z tree
    rw [rate a z q _ selected] at len
    refine ⟨qs.map turn,⟨turn β,turn_solve path⟩,by simpa using len,u,head,at_u,?_⟩
    rw [List.map_map,show turn ∘ (@turn n)=id by funext v; exact turn_twice v,List.map_id,first]
  intro z qs path len
  have closed := (move_iff (closedHole (complete.reaches z)) qs).mp path
  have back := turn_restore (β:=β) (A:=a.input β z) closed
  have small := Nat.le_trans len (room a width z)
  obtain ⟨i,vs,selected,_,low,avoid⟩ :=
    back.root_lower (a.static home z) (by simpa using small)
  have tree := a.tree_back z selected
  have tags := read_tree legible tree
  obtain ⟨y,yes,eq⟩ := (words i _).mp ⟨vs,tree,tags⟩
  have fee := rate a z _ i tags
  have positive := Nat.lt_of_lt_of_le ((a.root z).cost_pos i vs) low
  rw [List.length_map] at low avoid
  refine ⟨_,y,yes,?_,?_⟩
  · rw [eq]
    exact fee ▸ low
  change price a.K k.bias z _ (side y)=qs.length → OnlySide (turn β) qs (side y)
  rw [OnlySide,turn_twice,eq]
  intro tight
  have other := avoid (fee.trans tight)
  exact ⟨back.both_ends home positive other,other⟩

#print axioms rate
#print axioms room
#print axioms within_area
#print axioms prepared

theorem Ledger.map (h : Ledger p δ S label) (e : Change R S)
    (first : ∀ q y, label (e.expand q y) = side y)
    (second : ∀ q x, side (e.project q x) = label x) : Ledger p δ R side := by
  refine ⟨h.complete,h.small,?_,?_⟩
  · intro z q y good
    have u := h.write z q _ (e.good q y good)
    rw [first q y] at u
    exact u
  intro z qs path len
  obtain ⟨q,x,yes,lo,agree⟩ := h.read z qs path len
  refine ⟨q,_,e.sound _ _ yes,?_⟩
  rw [second]
  exact ⟨lo,agree⟩

section FromAIG
open DirectedTRVB AIG
variable {I G : Type} [DecidableEq I] [DecidableEq G]
    {d : Circuit I G} {is : Enum I} {gs : Enum G} {z : I}
    (b : AIG.Frame.Blueprint d is gs z)
    (pick : Fin m → I) (one : _root_.Marked.Injective pick)

def install (low : δ≤1) : Family (Site.wiring b pick one) (Site.raw b pick one (zeros m) δ)
    (Site.width b m) :=
  let h := Site.checks b pick one (zeros m) low
  ⟨h.1,zeros m,h.2.2.1,Site.factory b pick one (zeros m) low⟩

def emit (low : δ≤1) := (install b pick one low).panel (Site.at_corner b m)

theorem shape (low : δ≤1) : (emit b pick one low).side=Site.width b m := rfl

theorem emit_ok (low : δ≤1) (l : AIG.Layers d) :
    Ledger (emit b pick one low) δ (AIGModel l pick) (fun x => x z) := by
  letI := b.q.eq
  have h := Site.checks b pick one (zeros m) low
  exact prepared (install b pick one low) h.2.1 h.2.2.2 (Site.at_corner b m)
    (Nat.le_refl _) (Braid.words b.q.plan pick one l (Site.map b))
end FromAIG

variable {r : Nat}

def make (f : Form (PuzzleLogic.Raw m r)) (low : δ≤1) : Panel m :=
  emit (Grid.route f) (rawPin r) (raw_distinct r) low

theorem realization (f : Form (PuzzleLogic.Raw m r)) (low : δ≤1) :
    let p := make f low
    p.side ≤ degreeFive m r f.size ∧ Ledger p δ (Directed f) Prod.fst := by
  have h := emit_ok (Grid.route f) (rawPin r) (raw_distinct r) low (control f).schedule
  have bnd := Census.direct_bounded f r f.size (Nat.le_refl _) (Nat.le_refl _)
  rw [Grid.direct,Grid.Braid.emit_size] at bnd
  refine ⟨?_,h.map (directChange f) (fun _ _ => rfl) (fun _ _ => rfl)⟩
  rw [make,shape]
  exact bnd

#print axioms Ledger.map
#print axioms emit_ok
#print axioms make
#print axioms realization

end Grid.Realization
