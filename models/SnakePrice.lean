-- SPDX-License-Identifier: MIT
-- 任意主方盘的整条解都能插到蛇形环。其开销不限制为零或二。
import SnakeFinish
open ClearRows Parking OptimalSearch Belt.Reversed MDPad
open OptimalSearch.Sliding.Hard (Filled)
namespace MDStair
set_option maxHeartbeats 1000000
variable {k n N r t : Nat}
namespace Ring
variable {m : Fin k → Nat} {X : Puzzles m} {l : List (Fin k)} {R : Ring m N r}
  {localSteps : Fin k → List Pos} {fees : Fin k → Nat}

theorem emit_price (ok : Legal X) (d : Distinct l)
    (sol : ∀ i, Track (X i) (localSteps i) (rowGoal (m i)))
    (len : ∀ i, (localSteps i).length=Geo.score (m i) (X i)+fees i) :
    let w := R.emit localSteps l
    Track (R.pack X l R.base) w (rowGoal N) ∧
      w.length=Geo.score N (R.pack X l R.base)+total (l.map fees) ∧
      (∀ i, R.o i∈w) ∧ ∀ i, i∉l → ∀ q, q∈w → ¬Core (m i) (R.o i) q := by
  induction l with
  | nil =>
    refine ⟨R.bare.track,?_,fun i => Window.mem.mpr (Or.inl (R.gates i)),?_⟩
    · change (R.cells++[corner N]).length=Geo.score N R.base+2*0
      simp [R.bare.length]
    intro i _ q h
    apply R.avoid
    rcases Window.mem.mp h with h|h
    · simp [h]
    have eq : q=corner N := by simpa using h
    simp [eq]
  | cons i l ih =>
    obtain ⟨track,a,seen,open'⟩ := ih d.2
    have paint := (printed R.bare ok d.2).1
    obtain ⟨g,q,keep,f⟩ := Window.splice (paint.free i d.1) paint.full track (seen i)
      (open' i d.1) (ok.full i) (ok.blank i) (sol i)
    rw [pack_cons]
    refine ⟨g,?_,fun j => keep _ (seen j),?_⟩
    · change (insert (R.win i).o ((localSteps i).map (place (m i) (R.win i).o)) (R.emit localSteps l)).length=_
      rw [Window.plant_score (paint.free i d.1),q,a,len]
      rw [List.map_cons,total]
      omega
    intro j h z v b
    rcases f z v with old|inside
    · exact open' j (fun e => h (List.mem_cons_of_mem _ e)) z old b
    have eq := R.extent (i:=j) (j:=i) b.1 inside
    exact h (List.mem_cons.mpr (Or.inl eq))

end Ring

namespace Snake
variable {R : Ring (sizes n t) N 1} {X : Normal n} {w : List Pos} {d : Nat}

def fees (t d : Nat) (i : Fin (t+1)) : Nat := if i.val=0 then d else 2

theorem fee_sum (d t : Nat) : total ((Belt.indices (t+1)).map (fees t d))=d+2*t := by
  have a (l : List (Fin t)) : total ((l.map Fin.succ).map (fees t d))=2*l.length := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.map_cons,List.map_cons,total,ih]
      have eq : fees t d i.succ=2 := rfl
      rw [eq,List.length_cons]; omega
  rw [Belt.indices,List.map_cons,total,a,size_indices]
  rfl

theorem insert_any (ok : Legal (group X t)) (v : Track X w (rowGoal n))
    (len : w.length=Geo.score n X+d) :
    Track (output R X) (emit R w) (rowGoal N) ∧
      (emit R w).length=Geo.score N (output R X)+(d+2*t) := by
  have sol : ∀ i, Track (group X t i) (localWords t w i) (rowGoal (sizes n t i)) := by
    intro i
    cases i using Fin.cases with
    | zero => exact v
    | succ => exact Rotor.track
  have sizes' : ∀ i, (localWords t w i).length=
      Geo.score (sizes n t i) (group X t i)+fees t d i := by
    intro i
    cases i using Fin.cases with
    | zero => exact len
    | succ =>
      change Rotor.word.length=Geo.score 3 Rotor.rotor+2
      rw [Rotor.score]; rfl
  have p := R.emit_price ok (Belt.index_fresh _) sol sizes'
  refine ⟨p.1,?_⟩
  have x := p.2.1
  rw [fee_sum] at x
  exact x

theorem lift_any (ok : Legal (group X t))
    (v : Walk (RealEdge n) X (Geo.score n X+d) (rowGoal n)) :
    Walk (RealEdge N) (output R X) (Geo.score N (output R X)+(d+2*t)) (rowGoal N) := by
  obtain ⟨w,g,p⟩ := track_walk v
  obtain ⟨a,b⟩ := insert_any (R:=R) ok g p
  exact b ▸ a.walk

#print axioms insert_any
#print axioms lift_any
end Snake
end MDStair
