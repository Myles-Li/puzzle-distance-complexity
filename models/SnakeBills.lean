-- SPDX-License-Identifier: MIT
-- 主方盘由多个逻辑小盘组成。分层支付至少一次增距的要求。
import SnakeNest
import SnakePrice
namespace MDStair.Snake
open ClearRows Parking OptimalSearch Belt.Reversed MDPad
set_option maxHeartbeats 1400000
variable {n t N k s : Nat} {X : Normal n} {R : Ring (sizes n t) N 1}
  {l : List (Number N)} {m : Fin k → Nat}

def marker (R : Ring (sizes n t) N 1) (i : Fin t) (j : Number N) :=
  Core (sizes n t i.succ) (R.o i.succ) (cell N j)

theorem distinct_marker : ∀ i j y, marker R i y → marker R j y → i=j :=
  fun i j _ a b => Fin.succ_inj.mp (R.extent (i:=i.succ) (j:=j.succ) a.1 b.1)

theorem paid (ok : Legal (group X t)) (p : Log (output R X) s (rowGoal N) l) :
    ∀ i, i∈Belt.indices t → ∃ j, j∈l ∧ marker R i j := by
  have painted := (Ring.printed R.bare ok (Belt.index_fresh _)).1
  intro i a
  have ins : i.succ∈Belt.indices (t+1) := by
    rw [Belt.indices]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,a,rfl⟩)
  exact Window.charge (W:=R.win i.succ) (X:=Rotor.rotor) Rotor.full Rotor.blank
    Rotor.locked Rotor.moved (painted.done i.succ ins) p

theorem deleted (j : Number N) (l : List (Number N)) :
    count j l + (removeLabel j l).length=l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [count,List.length_cons]
    by_cases h : i=j
    · subst i
      rw [if_pos rfl,show removeLabel j (j::l)=removeLabel j l by simp [removeLabel]]
      omega
    rw [if_neg (Ne.symm h),
      show removeLabel j (i::l)=i::removeLabel j l by simp [removeLabel,h],List.length_cons]
    omega

theorem affordable (claim : ∀ i, i∈Belt.indices t → ∃ j, j∈l ∧ marker R i j)
    (low : l.length<t+k) : Window.Limited k l := by
  intro j
  have e := pay _ (distinct_marker (R:=R)) _ (Belt.index_fresh t) (j::removeLabel j l)
    (by
      intro i m
      obtain ⟨a,m,h⟩ := claim i m
      refine ⟨a,?_,h⟩
      by_cases eq : a=j
      · exact List.mem_cons.mpr (.inl eq)
      exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨m,decide_eq_true eq⟩))
  have z := e.1
  rw [size_indices,List.length_cons] at z
  have rel := deleted j l
  omega

theorem bill_two (b : Fin k → Bool) (g : Fin k → Number N → Prop)
    (sep : ∀ i j y, g i y → g j y → i=j)
    (away : ∀ i j y, g i y → marker R j y → False)
    (keys : List (Fin k)) (d : Distinct keys) (l : List (Number N))
    (claim : ∀ i, i∈Belt.indices t → ∃ j, j∈l ∧ marker R i j)
    (need : ∀ i, i∈keys → b i=true → ∃ j, j∈l ∧ g i j) :
    t+tally keys b≤l.length := by
  induction keys generalizing l with
  | nil =>
    have m := (pay _ (distinct_marker (R:=R)) _ (Belt.index_fresh t) l claim).1
    rw [size_indices] at m
    exact m
  | cons i keys ih =>
    have other : ∀ j, j∈keys → b j=true → ∃ a, a∈l ∧ g j a :=
      fun j m => need j (List.mem_cons_of_mem _ m)
    unfold tally
    rw [List.map_cons,total]
    split
    · rename_i h
      obtain ⟨a,m,hit⟩ := need i (List.Mem.head _) h
      have less := (remove_shorter a l).2 m
      have rest := ih d.2 (removeLabel a l)
        (by
          intro j q
          obtain ⟨y,m,e⟩ := claim j q
          have ne : y≠a := fun eq => away _ _ _ hit (eq ▸ e)
          exact ⟨y,List.mem_filter.mpr ⟨m,decide_eq_true ne⟩,e⟩)
        (by
          intro j q c
          obtain ⟨y,m,e⟩ := other j q c
          have ne : y≠a := by
            intro eq
            subst y
            have z := sep i j a hit e
            exact d.1 (z ▸ q)
          exact ⟨y,List.mem_filter.mpr ⟨m,decide_eq_true ne⟩,e⟩)
      unfold tally at rest
      omega
    rw [Nat.zero_add]
    exact ih d.2 l claim other
#print axioms bill_two

def Spaced (k : Nat) (R : Ring (sizes n t) N 1) :=
  ∀ i : Fin t, ∀ z, Old 3 (R.o i.succ) z → ¬Near k n (R.o (zero t)) z

variable {V : Ring m n} {Y : Puzzles m} {b : Fin k → Bool}

theorem deep (inner : Legal Y) (outer : Legal (group (V.board Y) t))
    (far : Spaced k R) (stop : Ring.Stops Y b)
    (p : Log (output R (V.board Y)) s (rowGoal N) l) :
    t+cost b ≤ l.length := by
  have unit := tally_cap (Belt.indices k) b
  rw [size_indices] at unit
  change cost b≤k at unit
  by_cases high : t+k≤l.length
  · omega
  have claim := paid outer p
  have cap := affordable claim (Nat.lt_of_not_ge high)
  let W : Window n N := R.win (zero t)
  have paint := (Ring.printed R.bare outer (Belt.index_fresh _)).1
  have outer_set : W.Set (V.board Y) (output R (V.board Y)) :=
    paint.set (i:=zero t) (by rw [Belt.indices]; exact List.Mem.head _)
  have pinner := (Ring.printed V.bare inner (Belt.index_fresh _)).1
  let g := fun i j => Near k (m i) ((V.win i).nest W).o (cell N j)
  have sep : ∀ i j y, g i y → g j y → i=j :=
    fun i j y a b => V.sep i j _ ((V.win i).down_near W a) ((V.win j).down_near W b)
  have gap : ∀ i j y, g i y → marker R j y → False :=
    fun i j y a e => far j (cell N y) e.1 ((V.win i).up_near W a)
  apply bill_two b g sep gap (Belt.indices k) (Belt.index_fresh k) l claim
  intro i mem lost
  have frame := (V.win i).set_inside W (pinner.set mem) outer_set
  apply Classical.byContradiction
  intro no
  have quiet : ((V.win i).nest W).Quiet k l := fun j m v => no ⟨j,m,v⟩
  exact stop i lost (Window.recover_limited (inner.full _) (inner.blank _) frame paint.short p cap quiet)

theorem stacked (inner : Legal Y) (ok : Legal (group (V.board Y) t)) (far : Spaced k R)
    (stop : Ring.Stops Y b) (sol : Ring.Solves Y b) :
    Exact (RealEdge N) (output R (V.board Y)) (rowGoal N)
      (Geo.score N (output R (V.board Y))+2*(t+cost b)) := by
  constructor
  · have e := Ring.upper V.bare inner (Belt.index_fresh _) sol
    rw [show 2*(t+cost b)=2*cost b+2*t by omega]
    exact lift_any ok e
  intro q w
  obtain ⟨l,p⟩ := record_walk w
  have h := deep inner ok far stop p
  have f := p.finish
  omega

#print axioms deep
#print axioms stacked
end MDStair.Snake

