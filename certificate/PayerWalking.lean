-- SPDX-License-Identifier: MIT
-- Walking Distance 的逐标签行、列实现。保留每张牌的主坐标，每一步把相邻层的一张牌移到空层。
import PayerPanels
open ClearRows Parking OptimalSearch OptimalSearch.Sliding Belt.Reversed
namespace Geo.Axis
variable {n b r k a q L : Nat} {x y X Y u S : Normal n}
  {v w : List (Full (Number n))} {P : List (Number n)}
  {α : Number n} {d : Bool}

abbrev Layer (n : Nat) := (Number n → Int) × Int

def layer (d : Bool) (x : Normal n) : Layer n :=
  (fun i => mainAxis d (x.1 i),mainAxis d x.2)

def shift (n : Nat) (x y : Layer n) :=
  (x.2+1=y.2 ∨ y.2+1=x.2) ∧
    ∃ i, x.1 i=y.2 ∧ ∀ j, y.1 j=(if j=i then x.2 else x.1 j)

noncomputable def walking (n : Nat) (d : Bool) (x : Normal n) :=
  minimum (fun m => Walk (shift n) (layer d x) m (layer d (rowGoal n)))

theorem coordinate {a : Full (Number n)} (move : Action n x a y) (d : Bool) :
    (a.2=d → shift n (layer d x) (layer d y)) ∧
    (a.2≠d → layer d x=layer d y) := by
  obtain ⟨ok,hit,dir⟩ := move
  have near := ok.2.2.1
  have uniform (i) : (layer d y).1 i =
      (if i=a.1 then (layer d x).2 else (layer d x).1 i) := by
    simp only [layer,ok.2.2.2.1,scatter]
    by_cases eq : i=a.1
    · simp [eq,hit]
    have diff : x.1 i≠y.2 := fun e => eq (ok.1.unique _ _ (e.trans hit.symm))
    simp [diff,eq]
  constructor
  · intro yes
    refine ⟨?_,a.1,by simp [layer,hit],uniform⟩
    cases d <;> simp [layer,mainAxis,yes,vertical,Adj] at dir near ⊢ <;> omega
  intro no
  have still : (layer d x).2=(layer d y).2 := by
    rw [dir] at no
    cases d <;> simp [layer,mainAxis,vertical,Adj] at no near ⊢ <;> omega
  refine Prod.ext ?_ still
  funext i
  rw [uniform]
  split
  · next eq =>
    rw [still]
    simp [layer,eq,hit]
  rfl

theorem counted (real : Charged (Action n) x w y) (d : Bool) :
    Walk (shift n) (layer d x) (axisCount d w) (layer d y) := by
  induction real with
  | root => exact .root
  | @snoc w a b t _ move ih =>
    obtain ⟨paid,idle⟩ := coordinate move d
    rw [axis_append,axisCount,axisCount]
    by_cases eq : t.2=d
    · rw [if_pos eq]
      exact .snoc ih (paid eq)
    rw [if_neg eq,←idle eq,Nat.add_zero]
    exact ih

theorem Pair.steady (p : Pair n d α x X Y y) : layer d x=layer d X ∧ layer d y=layer d Y := by
  have all (x : Normal n) (line : mainAxis d x.2=mainAxis d (x.1 α)) :
      layer d x=layer d (exchange x α) := by
    refine Prod.ext ?_ line
    funext i
    by_cases e : i=α <;> simp [Geo.Axis.layer,exchange,e,line]
  rw [p.first,p.last]
  exact ⟨all x p.line,all y (by rw [←p.same.1,←p.same.2];exact p.line)⟩

theorem Replay.walk (rw : Replay n d P x w) :
    Walk (shift n) (layer d x) (axisCount d w) (layer d (rowGoal n)) := by
  rcases rw with done|⟨i,z,X,Y,u,h,j,t,_,pair,first,mid,last,rfl⟩
  · exact counted done.1 d
  have step := counted mid.1 d
  rw [←pair.steady.1,←pair.steady.2] at step
  rw [axis_append,axis_append]
  exact ((counted first.1 d).join step).join (counted last.1 d)

theorem walking_le (exam : Exams n r x w) (d : Bool) : walking n d x≤axisCount d w := by
  obtain ⟨t,run,cnt⟩ := exam d [] (Nat.zero_le _)
  rw [←axis_same cnt d]
  exact minimum_le run.walk

#print axioms coordinate
#print axioms counted
#print axioms Replay.walk
#print axioms walking_le
-- MARKER
end Geo.Axis
