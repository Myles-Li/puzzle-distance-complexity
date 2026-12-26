/-
SPDX-License-Identifier: MIT
先从原空格循“现格到原格”追到新空格，随后每次选择未处理格中序号最大的根。
保留一个尚未处理的开口，开口和待接端之间的距离单独计费。
-/
import BasinPulse
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin.Ink
set_option maxHeartbeats 1100000
variable {n : Nat} {x y : Normal n} {z b : XY} {l : List (Number n)}
  {i : Number n}

def moved {n : Nat} (x y : Normal n) :=
  (labels n).filter (fun i => decide (x.1 i≠y.1 i))

theorem moved_iff : i∈moved x y ↔ x.1 i≠y.1 i := by
  simp [moved,List.mem_filter,complete_labels]

theorem fresh_filter {T : Type} (p : T → Bool) {l : List T} (ok : Distinct l) :
    Distinct (l.filter p) := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    rw [List.filter_cons]
    split
    · exact ⟨fun h => ok.1 (List.mem_filter.mp h).1,ih ok.2⟩
    exact ih ok.2

theorem moved_mass (x y : Normal n) :
    total ((moved x y).map (weight x y))=displacement n x y := by
  unfold moved displacement manhattan
  generalize labels n = us
  induction us with
  | nil => rfl
  | cons i us ih =>
    by_cases diff : x.1 i≠y.1 i
    · simp only [List.filter_cons,decide_eq_true diff,if_true,List.map_cons,total,ih]
    have same : x.1 i=y.1 i := Classical.byContradiction diff
    simp [List.filter_cons,same,total,weight,md] at *
    exact ih

theorem peel_mass (f : Number n → Nat) (ok : Distinct l) (mem : i∈l) :
    total (l.map f)=f i+total ((remove i l).map f) := by
  have clean : Distinct (i::remove i l) := by
    exact ⟨by simp [remove,List.mem_filter],fresh_filter _ ok⟩
  have a : ∀ j, j∈l → j∈i::remove i l := by
    intro j hj
    by_cases h : j=i
    · exact List.mem_cons.mpr (.inl h)
    exact List.mem_cons.mpr (.inr (List.mem_filter.mpr ⟨hj,decide_eq_true h⟩))
  have b : ∀ j, j∈i::remove i l → j∈l := by
    intro j hj
    rcases List.mem_cons.mp hj with rfl|h
    · exact mem
    exact (List.mem_filter.mp h).1
  exact Nat.le_antisymm (sum_subset f ok a) (sum_subset f clean b)

structure Tip (x y : Normal n) (z b : XY) (l : List (Number n)) : Prop where
  clear : ∀ i, i∈l → x.1 i≠z
  next : ∀ v, (v=z ∨ ∃ i, i∈l ∧ x.1 i=v) → v=b ∨ ∃ i, i∈l ∧ y.1 i=v

theorem first_tip (ox : Filled n x) (oy : Filled n y) : Tip x y x.2 y.2 (moved x y) := by
  refine ⟨fun i _ => ox.1.apart i,?_⟩
  intro v h
  have good : InBoard n v := by
    rcases h with e|⟨i,_,e⟩
    · rw [e]; exact ox.1.blank
    rw [←e]; exact ox.1.labeled i
  by_cases done : v=y.2
  · exact Or.inl done
  obtain ⟨i,here⟩ := oy.2 _ good done
  refine Or.inr ⟨i,moved_iff.mpr ?_,here⟩
  intro stay
  have same := stay.trans here
  rcases h with e|⟨j,hj,e⟩
  · exact ox.1.apart i (same.trans e)
  have ij := ox.1.unique i j (same.trans e.symm)
  subst j
  exact moved_iff.mp hj stay


theorem Tip.peel (t : Tip x y z b l) (ox : Filled n x)
    (m : i∈l) (front : z=b ∨ y.1 i=z) :
    Tip x y (x.1 i) (if z=b then y.1 i else b) (remove i l) := by
  refine ⟨?_,?_⟩
  · intro j hj eq
    exact (of_decide_eq_true (List.mem_filter.mp hj).2) (ox.1.unique j i eq)
  intro v h
  obtain ⟨j,mj,there⟩ : ∃ j, j∈l ∧ x.1 j=v := by
    rcases h with e|⟨j,hj,e⟩
    · exact ⟨i,m,e.symm⟩
    exact ⟨j,(List.mem_filter.mp hj).1,e⟩
  have away : v≠z := fun e => t.clear j mj (there.trans e)
  rcases t.next v (.inr ⟨j,mj,there⟩) with hit|⟨k,mk,here⟩
  · have ne : z≠b := fun e => away (hit.trans e.symm)
    exact .inl (by rw [if_neg ne]; exact hit)
  by_cases eq : k=i
  · subst k
    have : z=b := front.resolve_right (fun e => away (here.symm.trans e))
    exact .inl (by rw [if_pos this]; exact here.symm)
  exact .inr ⟨k,List.mem_filter.mpr ⟨mk,decide_eq_true eq⟩,here⟩

theorem choose_top {A : Type} (f : A → Nat) {u : List A} (nonempty : u≠[]) :
    ∃ i, i∈u ∧ ∀ j, j∈u → f j≤f i := by
  induction u with
  | nil => contradiction
  | cons i u ih =>
    by_cases empty : u=[]
    · subst u
      exact ⟨i,by simp,by simp⟩
    obtain ⟨k,mk,high⟩ := ih empty
    by_cases lt : f i≤f k
    · refine ⟨k,List.mem_cons.mpr (.inr mk),?_⟩
      intro j m
      rcases List.mem_cons.mp m with rfl|h
      · exact lt
      exact high j h
    refine ⟨i,List.mem_cons_self _ _,?_⟩
    intro j m
    rcases List.mem_cons.mp m with rfl|h
    · exact Nat.le_refl _
    exact Nat.le_trans (high j h) (by omega)

def goes (r : Option XY) (z : XY) : XY := r.getD z
def addRoot (r : Option XY) (rs : List XY) := match r with
  | none => rs
  | some v => v::rs

inductive Trace (x y : Normal n) : List (Number n) → XY → List XY → List Pulse → Prop where
  | stop (z : XY) : Trace x y [] z [] []
  | next {l : List (Number n)} {z : XY} {i : Number n} {rs : List XY} {tail : List Pulse}
      (r : Option XY) (w : List Dir) (m : i∈l) (nonempty : 0<w.length)
      (source : y.1 i=goes r z) (dest : x.1 i=go (goes r z) w)
      (follow : Trace x y (remove i l) (x.1 i) rs tail) :
      Trace x y l z (addRoot r rs) (tag r.isSome w++tail)


theorem unpack {r r' : Option XY} {rs rs' : List XY}
    (same : r.isSome=r'.isSome) (roots : addRoot r rs=addRoot r' rs') :
    r=r' ∧ rs=rs' := by
  cases r <;> cases r' <;> simp_all [addRoot]

theorem Trace.members {v : Normal n} {l' : List (Number n)} {rs : List XY} {w : List Pulse}
    (ox : Filled n x) (t : Trace x y l z rs w) (s : Trace x v l' z rs w)
    (j : Number n) (mem : j∈l) : j∈l' ∧ y.1 j=v.1 j := by
  induction t generalizing l' with
  | stop => contradiction
  | @next l z i rs tail r w _ hw source dest _ ih =>
    generalize er : addRoot r rs=roots, ew : tag r.isSome w++tail=word at s
    cases s with
    | stop =>
      have len := congrArg List.length ew
      rw [List.length_append,tag_len,List.length_nil] at len
      omega
    | @next _ _ k rs' tail' r' w' mk hw' source' dest' follow' =>
      obtain ⟨we,flags,te⟩ := tag_unique hw hw' ew
      obtain ⟨re,root⟩ := unpack flags er
      subst w' r' rs' tail'
      have ik := ox.1.unique i k (dest.trans dest'.symm)
      subst k
      by_cases hit : j=i
      · subst j
        exact ⟨mk,source.trans source'.symm⟩
      have m := ih follow' (List.mem_filter.mpr ⟨mem,decide_eq_true hit⟩)
      exact ⟨(List.mem_filter.mp m.1).1,m.2⟩

theorem Trace.unique {v : Normal n} {rs : List XY} {w : List Pulse}
    (ox : Filled n x) (oy : Filled n y) (ov : Filled n v)
    (t : Trace x y (moved x y) x.2 rs w) (s : Trace x v (moved x v) x.2 rs w) : y=v := by
  have eq (j : Number n) : y.1 j=v.1 j := by
    by_cases m : x.1 j≠y.1 j
    · exact (t.members ox s j (moved_iff.mpr m)).2
    by_cases q : x.1 j≠v.1 j
    · exact (s.members ox t j (moved_iff.mpr q)).2.symm
    exact (Classical.byContradiction m).symm.trans (Classical.byContradiction q)
  refine Prod.ext (funext eq) ?_
  by_cases same : y.2=v.2
  · exact same
  obtain ⟨j,hit⟩ := ov.2 _ oy.1.blank same
  exact False.elim (oy.1.apart j ((eq j).trans hit))

end Geo.Basin.Ink
