-- SPDX-License-Identifier: MIT
import GeoLocal
import GeoDistant

/-!
底部的封闭区域和上方的置换槽位拼接。路长恰等于曼哈顿和加二。
-/
open ClearRows Parking OptimalSearch Belt.Reversed
namespace Geo
open Nest
set_option maxHeartbeats 1000000
variable {n q k : Nat} {G : LocalGate n q k} {f g b c r t : Flow} {via stop : XY}

def LocalGate.board (G : LocalGate n q k) (stop : XY) (r : Flow) : Normal n :=
  (fun i => (r (G.send ((rowGoal n).1 i))).pos,stop)

def LocalGate.Frozen (G : LocalGate n q k) (r : Flow) :=
  ∀ v, G.region v → r v=⟨v,0⟩

theorem LocalGate.no_blank (G : LocalGate n q k) : ¬G.region (rowGoal n).2 :=
  fun h => (G.valid _ h).2.1 rfl

theorem LocalGate.locked (pos : 0<n) (fr : G.Frozen r) (stop : XY) :
    ClosedTiles n G.region (G.board stop r) := by
  constructor
  · intro i h
    have image := G.sealed _ h
    simp only [LocalGate.board,fr _ image]
    exact image
  obtain ⟨v,h,d⟩ := G.altered
  have legal := G.valid _ h
  obtain ⟨i,c⟩ := (goal_full pos).2 _ legal.1 legal.2.1
  refine ⟨i,c.symm ▸ h,?_⟩
  simp only [LocalGate.board,c,fr _ (G.sealed v h)]
  exact d

theorem LocalGate.wall (fr : G.Frozen r) (stop : XY) :
    Outward n G.region (G.board stop r) := by
  intro u v i h m home adj
  simp only [LocalGate.board,home,fr _ (G.sealed v m)]
  exact G.fence _ _ h m adj

theorem LocalGate.port_label (G : LocalGate n q k) (pos : 0<n) :
    ∃ id : Fin k → Number n, (∀ i j, id i=id j → i=j) ∧
      ∀ i, (rowGoal n).1 (id i)=G.port i := by
  have one (i) : ∃ l, (rowGoal n).1 l=G.port i :=
    (goal_full pos).2 _ (G.valid _ (G.legal i)).1 (G.valid _ (G.legal i)).2.1
  obtain ⟨id,h⟩ := Classical.axiomOfChoice one
  refine ⟨id,?_,h⟩
  intro i j eq
  apply G.unique
  rw [←h i,←h j,eq]

theorem LocalGate.rest (G : LocalGate n q k) (fr : G.Frozen r) (stop : XY)
    {i : Fin k} {l : Number n} (h : (rowGoal n).1 l=G.port i) :
    (G.board stop r).1 l=(rowGoal n).1 l := by
  simp only [LocalGate.board,h,G.fixed i,fr _ (G.legal i)]

theorem LocalGate.read (G : LocalGate n q k) (i : Fin k)
    {p : Nat → Perm q} (h : Reads p q f) (stop : XY) :
    Readable n q p (G.board stop f) := by
  intro j hj l v home
  have lt : (sample q j l).1<edge q := by simp only [sample,edge]; omega
  obtain ⟨_,_,_,_,_,_,act⟩ := G.motion i
  have eq : G.send (sample q j l)=sample q j l := (act _).2.2.resolve_right (by omega)
  simp only [LocalGate.board,home,eq]
  exact h j hj l

def LocalGate.Inlet (G : LocalGate n q k) (i : Fin k) (b : Flow) :=
  ∀ v, (b v).pos=G.send v ∧
    (b v).cost=md v (G.send v)+(if v=G.port i then 2 else 0) ∧
    (G.send v=v ∨ (edge q≤v.1 ∧ edge q<(G.send v).1))

theorem LocalGate.in_cost {i : Fin k} (access : G.Inlet i b) (seal : Sealed (edge q) t)
    (metric : Metric t) (v : XY) :
    (compose b t v).cost=md v (t (G.send v)).pos+(if v=G.port i then 2 else 0) := by
  obtain ⟨e,bill,h⟩ := access v
  simp only [compose,e,bill]
  rcases h with fixed|move
  · rw [fixed,metric]
    have zero : md v v=0 := by simp [md]
    omega
  rw [seal.1 _ (.inl move.2),Nat.add_zero]

theorem LocalGate.full_cost {i : Fin k} (access : G.Inlet i b) (pos : 0<n)
    (seal : Sealed (edge q) t) (metric : Metric t) (stop : XY)
    {l : Number n} (lab : (rowGoal n).1 l=G.port i) :
    total ((labels n).map (fun j => (compose b t ((rowGoal n).1 j)).cost))=
      score n (G.board stop t)+2 := by
  let F := fun j => (compose b t ((rowGoal n).1 j)).cost
  let W := weight (rowGoal n) (G.board stop t)
  have one (j) : F j=W j+(if (rowGoal n).1 j=G.port i then 2 else 0) :=
    LocalGate.in_cost access seal metric _
  have rest (j) (diff : j≠l) : F j=W j := by
    have ne : (rowGoal n).1 j≠G.port i :=
      fun eq => diff ((goal_full pos).1.unique _ _ (eq.trans lab.symm))
    rw [one,if_neg ne,Nat.add_zero]
  have bill := Belt.transfer F W (labels n) (clean_labels _) l (complete_labels _ l) rest
  have e : F l=W l+2 := by rw [one,if_pos lab]
  change total ((labels n).map F)=total ((labels n).map W)+2
  omega
end Geo
