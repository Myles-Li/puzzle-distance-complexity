/-
SPDX-License-Identifier: MIT
共同预算对单块、双块的必需收费。逐块位移和收费同奇偶。
两牌相对读序改变，至少有一牌在主轴上被收费。
-/
import AxisReady
open ClearRows Parking
namespace OptimalSearch.Sliding
set_option maxHeartbeats 1300000
variable {T : Type} [DecidableEq T] {n b : Nat} {P : List T}
  {x y s : Box (Sub P)} {a : Tag T} {w : List (Full T)} {l : List (Tag T)}

def watched (i : Sub P) (v : Bool) : Tag T := (some i.val,v)

theorem paid_iff (e : rule n P x a y) (i : Sub P) (v : Bool) :
    watched i v = a ↔ x.1 i=y.2 ∧ vertical x.2 y.2=v := by
  have axis := e.2.2.2.2.1
  have tag := e.2.2.2.2.2.2 i
  unfold watched
  constructor
  · intro eq
    subst a
    exact ⟨tag.mpr rfl,axis.symm⟩
  · rintro ⟨hit,hv⟩
    exact Prod.ext (tag.mp hit).symm (hv.symm.trans axis.symm)

theorem moved_or_fixed (e : rule n P x a y) (i : Sub P) (v : Bool) :
    let u := mainAxis v (x.1 i)
    let z := mainAxis v (y.1 i)
    if watched i v=a then (u+1=z ∨ z+1=u) else u=z := by
  have adj := e.2.2.1
  unfold Adj at adj
  simp only [paid_iff e,e.2.2.2.1,scatter]
  by_cases hit : x.1 i=y.2
  · cases v <;> simp [hit,vertical,mainAxis] <;> split <;> omega
  · simp [hit]

theorem counted (path : Charged (rule n P) s l y) (i : Sub P) (v : Bool) :
    let u := mainAxis v (s.1 i)
    let z := mainAxis v (y.1 i)
    (u-z).natAbs ≤ count (watched i v) l ∧
    (u-z+(count (watched i v) l:Int))%2=0 := by
  induction path with
  | root => simp [count]
  | @snoc t x y a _ e ih =>
    have move := moved_or_fixed e i v
    simp only [count_add,count,Nat.add_zero]
    dsimp only at ih move
    split at move <;> split <;> first | contradiction | omega

theorem rank_step (e : rule n P x a y) (i : Sub P) (v : Bool) (na : watched i v≠a) :
    keys n v false x i ≤ keys n v false y i+1 ∧
    keys n v false y i ≤ keys n v false x i+1 ∧
    (x.1 i≠y.2 → keys n v false x i=keys n v false y i) := by
  by_cases hit : x.1 i=y.2
  · have non : vertical x.2 y.2≠v := fun h => na ((paid_iff e i v).mpr ⟨hit,h⟩)
    have span := span_rank n v false e.2.2.1
    simp [width,non] at span
    simp [keys,hit,e.2.2.2.1,scatter]
    omega
  · simp [keys,e.2.2.2.1,scatter,hit]; omega

theorem keep_pair (e : rule n P x a y) (i j : Sub P) (v : Bool)
    (ni : watched i v≠a) (nj : watched j v≠a)
    (lt : keys n v false x i < keys n v false x j) :
    keys n v false y i < keys n v false y j := by
  have ne : i≠j := fun eq => by rw [eq] at lt; omega
  have hi := rank_step e i v ni
  have hj := rank_step e j v nj
  have dst : Proper n y.1 y.2 := by
    rw [e.2.2.2.1]
    exact preserve (Path.step e.2.1 e.2.2.1) e.1
  have diff : keys n v false y i≠keys n v false y j :=
    fun eq => ne (dst.unique i j (rank_injective v false (dst.labeled i) (dst.labeled j) eq))
  by_cases hit : x.1 i=y.2
  · have miss : x.1 j≠y.2 := fun eq => ne (e.1.unique i j (hit.trans eq.symm))
    have := hj.2.2 miss
    omega
  · have := hi.2.2 hit
    omega

theorem stable_pair (path : Charged (rule n P) s l y) (i j : Sub P) (v : Bool)
    (noI : count (watched i v) l=0) (noJ : count (watched j v) l=0)
    (lt : keys n v false s i < keys n v false s j) :
    keys n v false y i < keys n v false y j := by
  induction path with
  | root => exact lt
  | @snoc t x y a _ e ih =>
    simp only [count_add,count,Nat.add_zero] at noI noJ
    have ni : watched i v≠a := fun eq => by rw [if_pos eq] at noI; omega
    have nj : watched j v≠a := fun eq => by rw [if_pos eq] at noJ; omega
    rw [if_neg ni] at noI
    rw [if_neg nj] at noJ
    exact keep_pair e i j v ni nj (ih (by omega) (by omega))

theorem forget_tracked (i : Sub P) (v : Bool) (w : List (Full T)) :
    count (watched i v) (w.map (forget P))=count (i.val,v) w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | mk j u =>
      simp only [List.map_cons,count,ih]
      by_cases included : j∈P
      · simp [watched,forget,included]
      · have diff : i.val≠j := fun eq => included (eq ▸ i.property)
        simp [watched,forget,included,diff]

variable {u t : Box T}

theorem cover_manhattan (cover : Covers project (rule n) b u t w)
    (pos : 1≤b) (v : Bool) (i : T) :
    axis v u t i ≤ count (i,v) w := by
  obtain ⟨q,path,fit⟩ := cover [i] pos (by simp [Distinct])
  let j : Sub [i] := ⟨i,by simp⟩
  have pay := fit (watched j v)
  rw [forget_tracked] at pay
  have bound := Nat.le_trans (counted path j v).1 pay
  cases v <;> exact bound

def Conflict (n : Nat) (v : Bool) (u t : Box T) (i j : T) :=
  i≠j ∧ axis v u t i=0 ∧ axis v u t j=0 ∧
  pairFee (keys n v false u) (keys n v false t) i j=1

theorem no_charge (path : Charged (rule n P) (project P u) l (project P t))
    (fit : Fits P w l) (v : Bool) (i : Sub P)
    (same : axis v u t i.val=0) (small : count (i.val,v) w<2) :
    count (watched i v) l=0 := by
  have pay := fit (watched i v)
  rw [forget_tracked] at pay
  have parity := (counted path i v).2
  cases v <;> simp [axis,mdV,mdH,budgetH,mainAxis,project] at parity same <;>
    rw [same,Int.zero_add] at parity <;> omega

theorem cover_conflict (cover : Covers project (rule n) b u t w) (pair : 2≤b)
    {v : Bool} {i j : T} (edge : Conflict n v u t i j) :
    2≤count (i,v) w ∨ 2≤count (j,v) w := by
  obtain ⟨ne,ai,aj,bad⟩ := edge
  by_cases high : 2≤count (i,v) w
  · exact Or.inl high
  by_cases high' : 2≤count (j,v) w
  · exact Or.inr high'
  obtain ⟨q,path,fit⟩ := cover [i,j] pair (by simp [Distinct,ne])
  let I : Sub [i,j] := ⟨i,by simp⟩
  let J : Sub [i,j] := ⟨j,by simp⟩
  have noI := no_charge path fit v I ai (show count (i,v) w<2 by omega)
  have noJ := no_charge path fit v J aj (show count (j,v) w<2 by omega)
  unfold pairFee disagree at bad
  split at bad
  next dis =>
    rcases dis with ⟨lt,gt⟩ | ⟨lt,gt⟩
    · exact False.elim (Int.lt_irrefl _ (Int.lt_trans gt (stable_pair path I J v noI noJ lt)))
    · exact False.elim (Int.lt_irrefl _ (Int.lt_trans gt (stable_pair path J I v noJ noI lt)))
  next => contradiction

#print axioms counted
#print axioms cover_manhattan
#print axioms cover_conflict
end OptimalSearch.Sliding
