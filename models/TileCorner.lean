-- SPDX-License-Identifier: MIT
-- 无给定解时，已知最短长度之后只需两种各用两份见证的存在性判定。
import TileParallel
namespace TileNet.Ends
open Physical TileCharge PuzzleLogic Plateau Separation Tie
variable {n : Nat} {β : Pos n} {A : Board n} {w u v : List (Pos n)} {k : Nat}

def PairAt (β : Pos n) (A : Board n) (k : Nat)
    (R : Pos n → List (Pos n) → List (Pos n) → Prop) :=
  ∃ w u, (ordinary β).valid A w ∧ (ordinary β).valid A u ∧
    w.length=k ∧ u.length=k ∧ R β w u

theorem cut : ¬Mixed β w u ↔ ((front β w=back β w) ↔ (front β u=back β u)) := by
  unfold Mixed
  cases front β w <;> cases front β u <;> cases back β w <;> cases back β u <;> decide

theorem optimal_length (h : Exact (ordinary β) A k) (ok : Optimal (ordinary β) A w) :
    w.length=k := by
  obtain ⟨x,y,z⟩ := h.1
  exact Nat.le_antisymm (Nat.le_trans (ok.2.2 x y) z) (h.2 _ ok.1)

theorem from_length (h : Exact (ordinary β) A k) (ok : (ordinary β).valid A w) (e : w.length=k) :
    Optimal (ordinary β) A w := ⟨ok,by subst k; exact h⟩

theorem two_tests (c : Corner β) (b : A β=β) (opt : Exact (ordinary β) A k) :
    Disconnected β A ↔ PairAt β A k Opposite ∧ ¬PairAt β A k Mixed := by
  constructor
  · rintro ⟨w,best,other⟩
    obtain ⟨⟨_,_,_,u,ok,len,opp⟩,no⟩ := (criterion (w:=w)).mp ⟨c,b,best,other⟩
    have L := optimal_length opt best
    have all (v) (good : (ordinary β).valid A v) (size : v.length=k) :=
      (cut (β:=β) (w:=w) (u:=v)).mp
        (fun m => no ⟨v,good,.inr ⟨size.trans L.symm,m⟩⟩)
    refine ⟨⟨w,u,best.1,ok,L,len.trans L,opp⟩,?_⟩
    rintro ⟨x,y,p,q,j,t,mix⟩
    exact (cut.mpr ((all x p j).symm.trans (all y q t))) mix
  rintro ⟨⟨w,u,sol,valid,j,t,opp⟩,no⟩
  refine ⟨w,((criterion (β:=β) (A:=A) (w:=w)).mpr ⟨⟨c,b,sol,u,valid,t.trans j.symm,opp⟩,?_⟩).2.2⟩
  rintro ⟨v,ok,small|⟨len,mix⟩⟩
  · rw [j] at small
    exact Nat.not_lt_of_le (opt.2 _ ok) small
  exact no ⟨w,v,sol,ok,j,len.trans j,mix⟩

theorem either_end (c : Corner β) (b : A β=β) (best : Optimal (ordinary β) A w) :
    Other β A w ↔ Disconnected β A := by
  refine ⟨fun h => ⟨_,best,h⟩,?_⟩
  intro h
  obtain ⟨⟨x,y,g,f,j,l,opp⟩,nomix⟩ := (two_tests c b best.2).mp h
  have no : ¬ Negative β A w := by
    rintro ⟨v,legal,z|⟨e,m⟩⟩
    · exact Nat.not_lt_of_le (best.2.2 _ legal) z
    exact nomix ⟨w,v,best.1,legal,rfl,e,m⟩
  suffices pos : Positive β A w from (criterion.mpr ⟨pos,no⟩).2.2.2
  refine ⟨c,b,best.1,?_⟩
  by_cases t : front β w=front β x ∨ back β w=back β x
  · have eq := remaining (w:=w) (u:=x) (fun m => nomix ⟨w,x,best.1,g,rfl,j,m⟩) t
    exact ⟨y,f,l,fun p => opp.1 (eq.1.symm.trans p),fun p => opp.2 (eq.2.symm.trans p)⟩
  exact ⟨x,g,j,fun p => t (.inl p),fun p => t (.inr p)⟩

#print axioms two_tests
#print axioms either_end
end TileNet.Ends


