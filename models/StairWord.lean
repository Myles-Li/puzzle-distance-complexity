-- SPDX-License-Identifier: MIT
-- 显式输出阶梯走法。扫描到指定关口时插入子盘轨迹，保留原有的每一步。
import StairFinish
import MDRealWord
open ClearRows Parking OptimalSearch Belt.Reversed MDPad
open OptimalSearch.Sliding.Hard (Filled)
namespace MDStair
set_option maxHeartbeats 1100000
variable {k n N r : Nat} {A B C : Normal N} {p : Pos} {u v : List Pos}

def steps (n : Nat) (w : MDVisit.Word) := w.map (fun e => MDJoin.turn n e.2)

theorem track_steps {w : MDVisit.Word} (m : MDJoin.Follows N A w B) :
    Track A (steps N w) B := by
  induction m with
  | nil => exact .nil _
  | cons e _ stop _ ih =>
    rw [steps,List.map_cons,←stop]
    exact .cons e ih

def insert (p : Pos) (extra : List Pos) : List Pos → List Pos
  | [] => []
  | x::l => if x=p then x::(extra++l) else x::insert p extra l

theorem Track.insert_cut (q : Track A u C) (m : p∈u) (extra : List Pos) :
    ∃ a b B, u=a++b ∧ insert p extra u=a++(extra++b) ∧
      Track A a B ∧ B.2=p ∧ Track B b C := by
  induction q with
  | nil => contradiction
  | @cons A B C l e rest ih =>
    by_cases same : B.2=p
    · exact ⟨[B.2],l,B,rfl,by simp [insert,same],.cons e (.nil _),same,rest⟩
    obtain ⟨a,b,D,rfl,h,left,endpos,right⟩ := ih
      ((List.mem_cons.mp m).resolve_left (Ne.symm same))
    exact ⟨B.2::a,b,D,rfl,by rw [insert,if_neg same,h]; rfl,.cons e left,endpos,right⟩

namespace Window
variable {W : Window n N} {X : Normal n}

theorem splice (s : W.Fresh A) (a : Filled N A) (p : Track A u C) (hit : W.o∈u)
    (clear : ∀ q, q∈u → ¬Core n W.o q) (x : Filled n X) (b : X.2=corner n)
    (sol : Track X v (rowGoal n)) :
    let w := insert W.o (v.map (place n W.o)) u
    Track (W.plant X A) w C ∧ w.length=u.length+v.length ∧
         (∀ z, z∈u → z∈w) ∧ ∀ z, z∈w → z∈u ∨ Old n W.o z := by
  dsimp only
  obtain ⟨l,r,B,rfl,atG,first,now,last⟩ := p.insert_cut hit (v.map (place n W.o))
  rw [atG]
  obtain ⟨f,y⟩ := pass s a first (fun q m => clear q (mem.mpr (Or.inl m))) x b
  have middle := at_gate f (first.full a) now x b sol
  refine ⟨y.join (middle.join last),?_,?_,?_⟩
  · rw [List.length_append,List.length_append,List.length_append,List.length_map]; omega
  · intro z m
    simp only [mem] at m ⊢
    exact m.elim Or.inl (fun h => Or.inr (Or.inr h))
  intro z m
  simp only [mem] at m ⊢
  rcases m with a|b|c
  · exact Or.inl (Or.inl a)
  · obtain ⟨v,m,rfl⟩ := List.mem_map.mp b
    exact Or.inr (put_old _ (old_path sol _ m))
  exact Or.inl (Or.inr c)


end Window

namespace Ring
variable {m : Fin k → Nat} {X : Puzzles m} {l : List (Fin k)} {R : Ring m N r}
  {localSteps : Fin k → List Pos} {bad : Fin k → Bool}

def emit (R : Ring m N r) (localSteps : Fin k → List Pos) (l : List (Fin k)) :=
  l.foldr (fun i => insert (R.o i) ((localSteps i).map (place (m i) (R.o i))))
    (R.cells++[corner N])

theorem emit_ok (ok : Legal X) (d : Distinct l)
    (sol : ∀ i, Track (X i) (localSteps i) (rowGoal (m i)))
    (len : ∀ i, (localSteps i).length=Geo.score (m i) (X i)+2*(if bad i then 1 else 0)) :
    let w := R.emit localSteps l
    Track (R.pack X l R.base) w (rowGoal N) ∧
      w.length=Geo.score N (R.pack X l R.base)+2*tally l bad ∧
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
      unfold tally
      rw [List.map_cons,total]
      omega
    intro j h z v b
    rcases f z v with old|inside
    · exact open' j (fun e => h (List.mem_cons_of_mem _ e)) z old b
    have eq := R.extent (i:=j) (j:=i) b.1 inside
    exact h (List.mem_cons.mpr (Or.inl eq))

theorem supplied (R : Ring m N r) (ok : Legal X)
    (sol : ∀ i, Track (X i) (localSteps i) (rowGoal (m i)))
    (len : ∀ i, (localSteps i).length=Geo.score (m i) (X i)+2) :
    let w := R.emit localSteps (Belt.indices k)
    Track (R.board X) w (rowGoal N) ∧
      w.length=Geo.score N (R.board X)+2*k := by
  have h := R.emit_ok (bad:=fun _ => true) ok (Belt.index_fresh _) sol len
  refine ⟨h.1,?_⟩
  have cost := h.2.1
  rw [tally_all,size_indices] at cost
  exact cost

#print axioms emit_ok
#print axioms supplied
end Ring
end MDStair

