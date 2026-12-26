-- SPDX-License-Identifier: MIT
-- 单牌表数量下界。坐标是从一开始的（行，列），位移方向按数字牌而非空格计。
import RosterBoard
open ClearRows Parking OptimalSearch OptimalSearch.Sliding OptimalSearch.Sliding.Hard Belt.Reversed
namespace Geo.Roster
open Wind Drift
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {n k r m L : Nat} {a b c t p q : XY} {x y : Normal n}

-- 第 n 列中，前 k 行上原有的数字牌。
def Ends (k : Nat) (p : List (Number n)) :=
  p.length=k ∧ Distinct p ∧ ∀ i, i∈p ↔ (home i).1≤k ∧ (home i).2=n

variable {E : List (Number n)}

theorem choose_ends (fit : k<n) : ∃ E : List (Number n),Ends k E := by
  induction k with
  | zero =>
    refine ⟨[],rfl,trivial,?_⟩
    intro i
    have hi : InBoard n (home i) := (cell_inside n i).1
    unfold InBoard at hi
    simp [show ¬(home i).1≤0 by omega]
  | succ k ih =>
    obtain ⟨E,h,clean,all⟩ := ih (by omega)
    obtain ⟨i,eq⟩ := (goal_full (n:=n) (by omega)).2 ((k:Int)+1,(n:Int))
      (by simp [InBoard];omega) (by simp [rowGoal];omega)
    change home i=((k:Int)+1,(n:Int)) at eq
    refine ⟨i::E,by simp [h],⟨?_,clean⟩,?_⟩
    · rw [all,eq]
      simp;omega
    intro j
    rw [List.mem_cons,all]
    constructor
    · rintro (rfl|⟨low,high⟩)
      · rw [eq];simp
      exact ⟨by omega,high⟩
    rintro ⟨low,high⟩
    by_cases pos : (home j).1≤(k:Int)
    · exact .inr ⟨pos,high⟩
    apply Or.inl
    apply cell_inj n
    change home j=home i
    rw [eq]
    exact Prod.ext (by dsimp;omega) high

theorem at_end (ends : Ends k E) {i : Number n} (inside : i∈E) :
    1≤(home i).1 ∧ (home i).1≤k ∧ (home i).2=n ∧
      (board n k).1 i=((home i).1,1) := by
  obtain ⟨p,q⟩ := (ends.2.2 i).mp inside
  have ok : InBoard n (home i) := (cell_inside n i).1
  refine ⟨ok.1,p,q,?_⟩
  simp [board,rotateRows,ok.1,p,ok.2.2.1,ok.2.2.2,q]
  unfold InBoard at ok
  omega

theorem elsewhere (ends : Ends k E) {i : Number n} (out : i∉E) :
    (board n k).1 i=home i ∨
      (1≤(home i).1 ∧ (home i).1≤k ∧ 1≤(home i).2 ∧ (home i).2<n ∧
       (board n k).1 i=((home i).1,(home i).2+1)) := by
  by_cases low : (home i).1≤(k:Int)
  · have ok : InBoard n (home i) := (cell_inside n i).1
    have ne : (home i).2≠(n:Int) := fun e => out ((ends.2.2 i).mpr ⟨low,e⟩)
    refine .inr ⟨ok.1,low,ok.2.2.1,by unfold InBoard at ok;omega,?_⟩
    simp [board,rotateRows,ok.1,low,ok.2.2.1,ok.2.2.2,ne]
  exact .inl (by simp [board,rotateRows,low])

-- 以实盘路径在全标签投影中的匿名净位移为零，得到所有数字牌的水平净位移之和为零。
theorem sum_dx (path : Walk (RealEdge n) (board n k) m (rowGoal n)) :
    tot (fun i => (home i).2-((board n k).1 i).2) (labels n)=0 := by
  obtain ⟨_,_,_,_,_,exam⟩ := Axis.paid_walk path 0 0
  obtain ⟨w,run,_⟩ := exam true [] (Nat.zero_le _)
  obtain ⟨u,_,active⟩ := paid_signs run
  have zz (u : List (Wind.Real n)) : balance (none,false) (u.map (erase (labels n)))=0 := by
    induction u with
    | nil => rfl
    | cons a u ih =>
      rw [show a::u=[a]++u from rfl,List.map_append,Wind.plus,List.map_cons,List.map_nil,single]
      simp [erase,forget,complete_labels,ih]
  have z := zz u
  rw [active _ (clean_labels n)] at z
  have h (x : Normal n) : track false (project (labels n) x)=fun i => (x.1 i).2 := by
    funext i
    simp [track,project,complete_labels,mainAxis]
  rw [Drift.minus]
  simp only [potential,h] at z
  have same : mainAxis false (project (labels n) (board n k)).2=
      mainAxis false (project (labels n) (rowGoal n)).2 := rfl
  rw [same] at z
  change tot (fun i => ((rowGoal n).1 i).2) (labels n)-
    tot (fun i => ((board n k).1 i).2) (labels n)=0
  omega

theorem crop (E : List (Number n)) (clean : Distinct E) (v : Int) :
    tot (fun i => if i∈E then v else 0) (labels n)=E.length*v := by
  induction E with
  | nil => rw [Drift.flat _ _ (by simp)];simp
  | cons i E ih =>
    have eq : (fun j => if j∈i::E then v else 0)=
        fun j => (if j=i then v else 0)+(if j∈E then v else 0) := by
      funext j
      by_cases same : j=i
      · subst j
        simp [clean.1]
      simp [same]
    rw [eq,Drift.plus,collect i v _ (by simp) (fun j ne => by simp [Ne.symm ne]),ih clean.2]
    simp [Int.add_mul,Int.add_comm]

theorem md_exact (ends : Ends k E) (fit : k<n)
    (path : Walk (RealEdge n) (board n k) m (rowGoal n)) :
    score n (board n k)=k*(2*(n-1)) := by
  have eq (i) : (weight (rowGoal n) (board n k) i:Int) + ((home i).2-((board n k).1 i).2)=
      if i∈E then ((2*(n-1):Nat):Int) else 0 := by
    change (md (home i) ((board n k).1 i):Int)+_ = _
    by_cases inside : i∈E
    · obtain ⟨_,_,b,c⟩ := at_end ends inside
      rw [if_pos inside,c]
      simp only [md,b]
      omega
    rw [if_neg inside]
    rcases elsewhere ends inside with fixed|⟨_,_,_,_,shift⟩
    · simp [md,fixed]
    rw [shift]
    simp [md];omega
  have h := Drift.replace _ _ (labels n) (fun i _ => eq i)
  rw [Drift.plus,sum_dx path,Int.add_zero,crop E ends.2.1,ends.1] at h
  have a : (score n (board n k):Int)=((k*(2*(n-1)):Nat):Int) := by
    unfold score manhattan
    rw [Drift.cast,Int.ofNat_mul]
    exact h
  omega

#print axioms choose_ends
#print axioms sum_dx
#print axioms md_exact
end Geo.Roster
