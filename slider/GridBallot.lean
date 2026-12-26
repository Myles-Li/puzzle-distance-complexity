-- SPDX-License-Identifier: MIT
import GridCensus

/-!
实际棋盘上的两个方向判定同时成立。每张补全盘所有最短解
的方向均相同，计数只看外层输入，不计证明或最短解的重数。
-/
namespace Grid.Census
open Physical PuzzleLogic SwitchCost
variable {m q k : Nat} {Y : Type} {R : Data m q Y} {P : Bits m → Prop}
variable {p : Panel (width m q+q)}

theorem count_reads (q : Nat) (P : Bits m → Prop) (k : Nat) :
    Number (Reads q P) k ↔ Number P k := by
  have map {j : Nat} (n : Number P j) : Number (Reads q P) j := by
    obtain ⟨xs,⟨simple,all⟩,len⟩ := n
    refine ⟨xs.map (center q),⟨simple.map _ (fun _ _ e => center_one _ e),?_⟩,
      by rw [List.length_map,len]⟩
    intro w
    rw [List.mem_map]
    exact ⟨fun ⟨x,hit,eq⟩ => ⟨x,eq.symm,(all x).mp hit⟩,
      fun ⟨x,eq,ok⟩ => ⟨x,(all x).mpr ok,eq.symm⟩⟩
  refine ⟨?_,map⟩
  intro given
  obtain ⟨d,num⟩ := bitsHaveNumber P
  rwa [given.unique (map num)]

theorem verdict (h : Decides R P) (actual : Oriented p (Branch R) Prod.fst)
    (w : Word m q) :
    (Via p.blank (Face.entry p (zeros q) w) true ↔ Reads q P w) ∧
    (Must p.blank (Face.entry p (zeros q) w) true ↔ Reads q P w) := by
  have ok := possible h
  obtain ⟨z,d,best⟩ := exists_best ok (ticket w)
  rw [Face.entry,actual.via ok,actual.must ok]
  constructor
  · exact ⟨fun ⟨u,v,e,yes⟩ => (decide_side h w u v e).mp yes,
      fun hit => ⟨z,d,best,(decide_side h _ _ _ best).mpr hit⟩⟩
  exact ⟨fun all => (decide_side h _ _ _ best).mp (all z d best),
    fun hit u v e => (decide_side h w u v e).mpr hit⟩

theorem consensus (h : Decides R P) (actual : Oriented p (Branch R) Prod.fst)
    (A : Board p.side) (ok : (Face.mask p (zeros q)).fill A) :
    ∃ i, Via p.blank A i ∧ Must p.blank A i := by
  obtain ⟨w,rfl⟩ := (Face.cube actual.complete (zeros q)).onto A ok
  have live := possible h
  obtain ⟨z,d,best⟩ := exists_best live (ticket w)
  refine ⟨d.1,?_,?_⟩
  · rw [Face.entry,actual.via live]
    exact ⟨z,d,best,rfl⟩
  rw [Face.entry,actual.must live]
  intro u v optimal
  have e := (decide_side h w u v optimal).trans (decide_side h _ _ _ best).symm
  cases a : v.1 <;> cases b : d.1 <;> simp_all only [Bool.false_eq_true,iff_true,iff_false,
    not_true_eq_false,not_false_eq_true]

def tally (a : Offer) (test : Physical.Pos a.n → Board a.n → Bool → Prop) (k : Nat) :=
  Number (fun A => a.fill A ∧ test a.blank A true) k

theorem count (h : Decides R P) (actual : Oriented p (Branch R) Prod.fst) (k : Nat) :
    let a := Face.mask p (zeros q)
    (tally a Via k ↔ Number P k) ∧ (tally a Must k ↔ Number P k) := by
  have c := Face.cube actual.complete (zeros q)
  exact ⟨(c.parsimonious (fun w => (verdict h actual w).1) _).trans (count_reads _ _ _),
    (c.parsimonious (fun w => (verdict h actual w).2) _).trans (count_reads _ _ _)⟩

#print axioms count_reads
#print axioms verdict
#print axioms consensus
#print axioms count
end Grid.Census
