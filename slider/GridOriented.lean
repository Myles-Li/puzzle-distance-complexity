-- SPDX-License-Identifier: MIT
import GridScale

/-!
从有根读出的可见位序，到标准右下角空格的首尾方向。
这里的每一步都是实际有限盘的相邻滑步。
-/
namespace Grid
open Physical TileCharge PuzzleLogic SwitchCost Upper.Forge
variable {m n : Nat} {k : Kit} {w : Wires m} {seed : Bits m} {β : Pos n}
  {Y : Type} {R : Bits m → Y → Prop} {side : Y → Bool} {p : Panel m}

structure Oriented (p : Panel m) (R : Bits m → Y → Prop) (side : Y → Bool) : Prop where
  complete : Complete p
  valid : p.Valid R
  write : ∀ z q y, R q y → ∃ qs, p.rule.valid (p.board z) qs ∧
    qs.length = p.base + 2*distance z q ∧ Starts qs (side y)
  read : ∀ z qs, p.rule.valid (p.board z) qs → qs.length ≤ p.base + 2*m →
    ∃ q y, R q y ∧ p.base + 2*distance z q ≤ qs.length ∧
      (p.base + 2*distance z q = qs.length → OnlySide p.blank qs (side y))

theorem Family.oriented (a : Family w k n) (names : Named k) (read : Readable k (w.tags seed))
    (home : emb β = corner0) (bias : k.bias = 0) (width : m ≤ k.M)
    (words : Describes w k R side) : Oriented (a.panel home) R side := by
  have legible := other_seed read a.seed
  have complete := a.complete home width
  refine ⟨complete,a.valid names read home bias width words,?_,?_⟩
  · intro z q y yes
    have word := (words (side y) q).mpr ⟨y,yes,rfl⟩
    obtain ⟨qs,path,len,u,head,_,at_u,first,_⟩ := a.make_word names legible home bias z word
    refine ⟨qs.map turn,⟨turn β,turn_solve path⟩,by simpa using len,u,head,at_u,?_⟩
    rw [List.map_map,show turn ∘ (@turn n)=id by funext v; exact turn_twice v,List.map_id,first]
  intro z qs path len
  have closed := (move_iff (closedHole (complete.reaches z)) qs).mp path
  have back := turn_restore (β:=β) (A:=a.input β z) closed
  obtain ⟨i,q,word,low,tight⟩ := a.read_word legible home bias width z back (by simpa using len)
  obtain ⟨y,yes,eq⟩ := (words i q).mp word
  rw [List.length_map] at low tight
  refine ⟨q,y,yes,low,?_⟩
  change a.K + 2*distance z q = qs.length → OnlySide (turn β) qs (side y)
  rw [OnlySide,turn_twice,eq]
  exact tight

#print axioms Family.oriented

def BestSide (R : Bits m → Y → Prop) (z q : Bits m) (y : Y) :=
  R q y ∧ ∀ u v, R u v → distance z q ≤ distance z u

namespace Oriented

theorem decode (h : Oriented p R side) (sat : Feasible R) (z : Bits m) (qs : List (Pos p.side))
    (opt : Optimal p.rule (p.board z) qs) :
    ∃ q y, BestSide R z q y ∧ qs.length = p.base + 2*distance z q ∧
      OnlySide p.blank qs (side y) := by
  have enough : qs.length ≤ p.base + 2*m :=
    opt.2.threshold.mp ((h.complete.standard h.valid).cap sat z)
  obtain ⟨q,y,yes,low,tight⟩ := h.read z qs opt.1 enough
  have small (u : Bits m) (v : Y) (ok : R u v) : qs.length ≤ p.base + 2*distance z u := by
    obtain ⟨ts,path,len,_⟩ := h.write z u v ok
    exact Nat.le_trans (opt.2.2 _ path) (Nat.le_of_eq len)
  have eq := Nat.le_antisymm (small _ _ yes) low
  exact ⟨q,y,⟨yes,fun u v ok => by have := small u v ok; omega⟩,eq,tight eq.symm⟩

theorem encode (h : Oriented p R side) {z q : Bits m} {y : Y}
    (best : BestSide R z q y) :
    ∃ qs, Optimal p.rule (p.board z) qs ∧ Starts qs (side y) := by
  obtain ⟨qs,path,len,first⟩ := h.write z q y best.1
  have exactCost := ((h.complete.standard h.valid).exact ⟨q,y,best.1⟩ z
    (distance z q)).mpr ⟨⟨q,y,best.1,rfl⟩,best.2⟩
  exact ⟨qs,(exactCost.optimal path).mpr len,first⟩

theorem via (h : Oriented p R side) (sat : Feasible R) (z : Bits m) (i : Bool) :
    Via p.blank (p.board z) i ↔ ∃ q y, BestSide R z q y ∧ side y = i := by
  constructor
  · rintro ⟨qs,opt,first⟩
    obtain ⟨q,y,best,_,both⟩ := h.decode sat z qs opt
    exact ⟨q,y,best,both.starts.unique first⟩
  rintro ⟨q,y,best,rfl⟩
  exact h.encode best

theorem must (h : Oriented p R side) (sat : Feasible R) (z : Bits m) (i : Bool) :
    Must p.blank (p.board z) i ↔ ∀ q y, BestSide R z q y → side y = i := by
  constructor
  · intro all q y best
    obtain ⟨qs,opt,first⟩ := h.encode best
    exact first.unique (all.2 _ opt)
  intro force
  refine ⟨(h.complete.standard h.valid).reach sat z,?_⟩
  intro qs opt
  obtain ⟨q,y,best,_,both⟩ := h.decode sat z qs opt
  rw [← force _ _ best]
  exact both.starts

#print axioms decode
#print axioms encode
#print axioms via
#print axioms must
end Oriented

end Grid
