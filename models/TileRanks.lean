-- SPDX-License-Identifier: MIT
-- 可选的有限连通证书。每条片内线只给一个自然数秩，非根线至少有一个相邻小秩前驱。
import TileKit
namespace Tiles.Map
open TileCharge Coarse
variable {a : Map} {m : Int} {P j i k : Nat} {Q : Bool → Nat}
  {b : Cell} {u : Port} {rest : List Nat} {F R : Cell → Nat → Prop}

def Descent (a : Map) (j : Nat) (R : Cell → Nat → Prop) :=
  ∃ rank : Cell → Nat → Nat, ∀ b i, a.Used b i → a.label b i=j → R b i ∨
    ∃ u k, a.lead b u=some i ∧ a.lead (u.neighbor b) u.flip=some k ∧
      rank (u.neighbor b) k < rank b i

def Begins (a : Map) (p : Cell) (t : Bool) (b : Cell) (i : Nat) :=
  b=source ∧ a.Ray p t i

structure Ranks (a : Map) (P : Nat) (Q : Bool → Nat) (rest : List Nat) : Prop where
  plain : ∀ j, j∈rest → ∃ b i, a.Used b i ∧ a.label b i=j ∧
    a.Descent j (fun c k => c=b ∧ k=i)
  center : a.Descent P (fun b i => ∃ t, a.Begins elbow t b i)
  tails : ∀ t, a.Descent (Q t) (a.Begins source t)

theorem Verified.equal (h : a.Verified m P Q) (f : a.lead b u=some i)
    (g : a.lead (u.neighbor b) u.flip=some k) :
    a.label b i=a.label (u.neighbor b) k := by
  obtain ⟨l,v,e⟩ := h.paired _ _ _ f
  have eq := Option.some.inj (v.symm.trans g)
  subst l
  exact e

theorem Verified.along (h : a.Verified m P Q) (c : a.Closed j F) (name : a.label b i=j)
    (f : a.lead b u=some i) (g : a.lead (u.neighbor b) u.flip=some k) :
    F b i ↔ F (u.neighbor b) k := by
  refine ⟨c _ _ _ _ name f g,?_⟩
  have paired : a.lead (u.flip.neighbor (u.neighbor b)) u.flip.flip = some i := by simpa using f
  have t := c _ _ _ _ ((h.equal f g).symm.trans name) g paired
  simpa using t

theorem Verified.descend (h : a.Verified m P Q) (d : a.Descent j R) (c : a.Closed j F)
    (base : ∀ b i, R b i → F b i) : ∀ b i, a.Used b i → a.label b i=j → F b i := by
  obtain ⟨rank,step⟩ := d
  intro b i
  generalize e : rank b i=t
  induction t using Nat.strongInductionOn generalizing b i with
  | ind t ih =>
    intro used name
    rcases step b i used name with root | ⟨u,k,f,g,small⟩
    · exact base _ _ root
    have n := (h.equal f g).symm.trans name
    obtain ⟨p,v⟩ := (h.term _ _ _ g).1
    exact (h.along c name f g).mpr (ih _ (by rw [← e]; exact small) _ _ rfl ⟨_,_,v⟩ n)

theorem Verified.fibers_of_ranks (h : a.Verified m P Q) (ranks : a.Ranks P Q rest) :
    a.Fibers P Q rest := by
  constructor
  · intro j mem
    obtain ⟨b,i,u,n,_⟩ := ranks.plain _ mem
    exact ⟨b,i,u,n⟩
  · intro j mem F closed light
    obtain ⟨x,y,_,_,d⟩ := ranks.plain _ mem
    have both : a.Closed j (fun b i => F x y ↔ F b i) := by
      intro b i u k name f g eq
      exact eq.trans (h.along closed name f g)
    have all := h.descend d both (by rintro _ _ ⟨rfl,rfl⟩; exact Iff.rfl)
    obtain ⟨b,i,v,n,t⟩ := light
    exact fun c k w m => (all _ _ w m).mp ((all _ _ v n).mpr t)
  · intro F closed initial
    apply h.descend ranks.center closed
    rintro _ i ⟨t,rfl,ray⟩
    exact initial _ _ ray
  intro t F closed initial
  apply h.descend (ranks.tails t) closed
  rintro _ i ⟨rfl,ray⟩
  exact initial _ ray

theorem Params.from_ranks {d : Params} {t : Nat} (h : a.Verified (t:Int) d.P d.Q)
    (ranks : a.Ranks d.P d.Q d.rest) (g : d.Compatible a) (bank : Nat → Grid.Parts) :
    Upper.Forge.Spec (d.kit a bank) (d.boardSize t) ∧ Grid.Marked (d.kit a bank) d.tags :=
  Params.build h (h.fibers_of_ranks ranks) g bank

#print axioms Verified.fibers_of_ranks
#print axioms Params.from_ranks
end Tiles.Map

