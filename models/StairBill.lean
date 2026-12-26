-- SPDX-License-Identifier: MIT
-- 逐盘插入旧解。每次只占用该子盘的旧区域，尚未插入的关口仍能访问。
import StairPack
import PadLogBill
open ClearRows Parking OptimalSearch Belt.Reversed MDPad
open OptimalSearch.Sliding.Hard (Filled)
namespace MDStair
set_option maxHeartbeats 1300000
variable {k N : Nat} {n : Fin k → Nat}
def tally (l : List (Fin k)) (bad : Fin k → Bool) :=
  total (l.map (fun i => if bad i then 1 else 0))

theorem tally_cap (l : List (Fin k)) (bad : Fin k → Bool) :
    tally l bad≤l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons i l ih =>
    unfold tally at *
    rw [List.map_cons,total,List.length_cons]
    split <;> omega

theorem tally_all (l : List (Fin k)) : tally l (fun _ => true)=l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    unfold tally at *
    rw [List.map_cons,total,List.length_cons,ih]
    change 1+_= _; omega

namespace Ring
variable {U : Normal N} {X : Puzzles n} {l : List (Fin k)} {R : Ring n N}
  {bad : Fin k → Bool}

def Solves (X : Puzzles n) (bad : Fin k → Bool) :=
  ∀ i, Walk (RealEdge (n i)) (X i)
    (Geo.score (n i) (X i)+2*(if bad i then 1 else 0)) (rowGoal (n i))

def Stops (X : Puzzles n) (bad : Fin k → Bool) :=
  ∀ i, bad i=true →
    ¬Walk (RealEdge (n i)) (X i) (Geo.score (n i) (X i)) (rowGoal (n i))

theorem paths {r : Nat} {R : Ring n N r} (h : R.Bare U) (ok : Legal X) (d : Distinct l) (sol : Solves X bad) :
    ∃ w, Track (R.pack X l U) w (rowGoal N) ∧
      w.length=Geo.score N (R.pack X l U)+2*tally l bad ∧
      (∀ i, R.o i∈w) ∧ ∀ i, i∉l → ∀ q, q∈w → ¬Core (n i) (R.o i) q := by
  induction l with
  | nil =>
    refine ⟨_,h.track,?_,fun i => Window.mem.mpr (Or.inl (R.gates i)),?_⟩
    · change _=Geo.score N U+2*0
      simp [h.length]
    intro i _ q m
    apply R.avoid
    rcases Window.mem.mp m with m|m
    · simp [m]
    have eq : q=corner N := by simpa using m
    simp [eq]
  | cons i l ih =>
    obtain ⟨v,track,len,seen,open'⟩ := ih d.2
    have paint := (printed h ok d.2).1
    obtain ⟨u,p,s⟩ := track_walk (sol i)
    obtain ⟨w,g,q,keep,f⟩ := Window.graft (paint.free i d.1) paint.full track (seen i)
      (open' i d.1) (ok.full i) (ok.blank i) p
    rw [pack_cons]
    refine ⟨w,g,?_,fun j => keep _ (seen j),?_⟩
    · rw [Window.plant_score (paint.free i d.1),q,len,s]
      unfold tally
      rw [List.map_cons,total]
      omega
    intro j m z a b
    rcases f z a with old|inside
    · exact open' j (fun e => m (List.mem_cons_of_mem _ e)) z old b
    have eq := R.extent (i:=j) (j:=i) b.1 inside
    exact m (List.mem_cons.mpr (Or.inl eq))

theorem upper {r : Nat} {R : Ring n N r} (h : R.Bare U) (ok : Legal X) (d : Distinct l) (sol : Solves X bad) :
    Walk (RealEdge N) (R.pack X l U)
      (Geo.score N (R.pack X l U)+2*tally l bad) (rowGoal N) := by
  obtain ⟨_,w,len,_⟩ := paths h ok d sol
  exact len ▸ w.walk

theorem lower (h : R.Bare U) (ok : Legal X) (d : Distinct l) (cap : l.length≤k)
    (bound : Stops X bad) {g : Nat} (w : Walk (RealEdge N) (R.pack X l U) g (rowGoal N)) :
    Geo.score N (R.pack X l U)+2*tally l bad≤g := by
  obtain ⟨r,p⟩ := record_walk w
  have f := p.finish
  have high := tally_cap l bad
  by_cases a : r.length≤k
  · have c := (printed h ok d).1
    have bill : tally l bad≤r.length := by
      apply R.billOn bad l d r
      intro i m b
      apply Classical.byContradiction
      intro off
      have quiet : (R.win i).Quiet k r := fun j t z => off ⟨j,t,z⟩
      exact bound i b (Window.recover (ok.full _) (ok.blank _) (c.set m) c.short p a quiet)
    omega
  omega

#print axioms paths
#print axioms lower
#print axioms upper
end Ring
end MDStair
