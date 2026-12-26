/-
SPDX-License-Identifier: MIT
每次只动一张牌，这张牌的分差恰为整盘分差，且绝对值一。
空格回家时评分为偶数，由此排除评分至多三的可解非终局。
-/
import TinyGreedy
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
open Geo.Basin.Mark
namespace Geo.Basin.Tiny
set_option maxHeartbeats 1350000
variable {n k l r p R : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}


def wt (x : Normal n) := weight (rowGoal n) x
def light (x : Normal n) := ∀ i, wt x i≤1

theorem slide (e : RealEdge n x y) (hit : x.1 i=y.2) :
    y.1 i=x.2 ∧ (∀ j, j≠i → y.1 j=x.1 j) ∧
    score n x+wt y i=score n y+wt x i := by
  have others (j) (ne : j≠i) : y.1 j=x.1 j := by
    have away : x.1 j≠y.2 := fun eq => ne (e.1.unique _ _ (eq.trans hit.symm))
    rw [e.2.2.2.1]
    simp [scatter,away]
  have rest (j) (ne : j≠i) : wt x j=wt y j := by rw [wt,wt,weight,weight,others j ne]
  exact ⟨by rw [e.2.2.2.1];simp [scatter,hit],others,
    Belt.transfer (wt x) (wt y) (labels n) (clean_labels n) i (complete_labels n i) rest⟩

theorem delta (e : RealEdge n x y) :
    score n x=score n y+1 ∨ score n y=score n x+1 := by
  obtain ⟨i,hit⟩ := e.2.2.2.2
  obtain ⟨new,_,balance⟩ := slide e hit
  have diff : wt x i=wt y i+1 ∨ wt y i=wt x i+1 := by
    unfold wt weight md
    rw [hit,new]
    have near := e.2.2.1
    unfold Adj at near
    omega
  omega

theorem parity (w : Walk (RealEdge n) x k y) :
    (score n x+potential x.2)%2=(score n y+potential y.2)%2 := by
  induction w with
  | root => rfl
  | @snoc _ v w _ e ih =>
    have alt := delta e
    have one : potential v.2=potential w.2+1 ∨ potential w.2=potential v.2+1 := by
      have near := e.2.2.1
      have bv := e.1.blank
      have bw := e.2.1
      simp only [potential,InBoard,Adj] at near bv bw ⊢
      omega
    omega

theorem wrong (ne : x.1 i≠(rowGoal n).1 i) : 0<wt x i := Exit.md_pos (Ne.symm ne)

theorem mismatch (home : x.2=(rowGoal n).2) (diff : x≠rowGoal n) :
    ∃ i, x.1 i≠(rowGoal n).1 i := by
  apply Classical.byContradiction
  intro same
  exact diff (Prod.ext (funext fun i => Classical.byContradiction fun e => same ⟨i,e⟩) home)

theorem few (ok : Filled n x) (gt : Filled n (rowGoal n)) (home : x.2=(rowGoal n).2)
    (small : score n x≤1) : x=rowGoal n := by
  apply Classical.byContradiction
  intro diff
  obtain ⟨i,ne⟩ := mismatch home diff
  have free : (rowGoal n).1 i≠x.2 := by rw [home];exact gt.1.apart _
  obtain ⟨j,atJ⟩ := ok.2 _ (gt.1.labeled i) free
  have ij : i≠j := fun e => ne (e.symm ▸ atJ)
  have ne' : x.1 j≠(rowGoal n).1 j := fun e => ij (gt.1.unique _ _ (atJ.symm.trans e))
  have two : total ([i,j].map (wt x))≤score n x :=
    sum_subset _ (by simp [Distinct,ij]) (fun v _ => complete_labels n v)
  simp only [List.map_cons,List.map_nil,total] at two
  have := wrong ne
  have := wrong ne'
  omega

theorem small_home (ok : Solvable n x) (home : x.2=(rowGoal n).2) (small : score n x≤3) :
    x=rowGoal n := by
  obtain ⟨full,k,path⟩ := ok
  have big : 0<n := by
    have b := full.1.blank
    unfold InBoard at b
    omega
  have gt := goal_full big
  have odd := parity path
  rw [home,zero_score] at odd
  have atMost : score n x≤2 := by omega
  clear odd small
  apply Classical.byContradiction
  intro diff
  obtain ⟨i,ne⟩ := mismatch home diff
  have free : (rowGoal n).1 i≠x.2 := by rw [home];exact gt.1.apart _
  obtain ⟨j,atJ⟩ := full.2 _ (gt.1.labeled i) free
  have ij : i≠j := fun e => ne (e.symm ▸ atJ)
  have ne' : x.1 j≠(rowGoal n).1 j := fun e => ij (gt.1.unique _ _ (atJ.symm.trans e))
  have rest (v : Number n) (vi : v≠i) (vj : v≠j) : x.1 v=(rowGoal n).1 v := by
    apply Classical.byContradiction
    intro bad
    have three : total ([v,i,j].map (wt x))≤score n x :=
      sum_subset _ (by simp [Distinct,vi,vj,ij]) (fun a _ => complete_labels n a)
    simp only [List.map_cons,List.map_nil,total] at three
    have := wrong ne
    have := wrong ne'
    have := wrong bad
    omega
  have here : x.1 i≠(rowGoal n).2 := by rw [←home];exact full.1.apart _
  obtain ⟨v,e⟩ := gt.2 _ (full.1.labeled i) here
  have vi : v≠i := by intro h;subst v;exact ne e.symm
  have vj : v=j := Classical.byContradiction fun h => vi (full.1.unique _ _ ((rest v vi h).trans e))
  subst v
  have swapGoal : image (swap (x.1 i) ((rowGoal n).1 i)) x=rowGoal n := by
    refine Prod.ext ?_ (by simp only [image,swap,if_neg (Ne.symm (full.1.apart i)),if_neg (Ne.symm free)];exact home)
    funext t
    by_cases ti : t=i
    · subst t; simp [image,swap]
    by_cases tj : t=j
    · subst t; simp [image,swap,atJ,Ne.symm ne,e]
    have same := rest t ti tj
    have a : x.1 t≠x.1 i := fun h => ti (full.1.unique _ _ h)
    have b : x.1 t≠(rowGoal n).1 i := fun h => tj (full.1.unique _ _ (h.trans atJ.symm))
    simp only [image,swap,if_neg a,if_neg b]
    exact same
  exact single_impossible full gt path home (full.1.labeled _) (gt.1.labeled _) ne swapGoal

theorem lighter (e : RealEdge n x y) (gain : score n x=score n y+1) (u : light x) :
    light y := by
  obtain ⟨i,hit⟩ := e.2.2.2.2
  obtain ⟨_,others,eq⟩ := slide e hit
  intro j
  by_cases same : j=i
  · subst j
    have := u i
    omega
  rw [wt,weight,others _ same]
  exact u _

theorem descending (p : Falls n x k y) (u : light x) : light y := by
  induction p with
  | start => exact u
  | move _ e gain ih => exact lighter e gain ih

theorem lowering (ok : Solvable n x) (small : score n x≤3) (u : light x)
    (diff : x≠rowGoal n) :
    ∃ y, RealEdge n x y ∧ score n x=score n y+1 := by
  have away : x.2≠(rowGoal n).2 := fun h => diff (small_home ok h small)
  have big : 0<n := by
    have b := ok.1.1.blank
    unfold InBoard at b
    omega
  obtain ⟨i,belongs⟩ := (goal_full big).2 _ ok.1.1.blank away
  have dist : md x.2 (x.1 i)≤1 := by rw [←belongs];exact u _
  have near : Adj x.2 (x.1 i) := by
    have positive := Exit.md_pos (Ne.symm (ok.1.1.apart i))
    unfold md at positive dist
    unfold Adj
    omega
  have state : Belt.Solid n x := ok.1
  obtain ⟨e,_⟩ := state.take (ok.1.1.labeled i) near
  obtain ⟨land,_,eq⟩ := slide (i:=i) e rfl
  have new : wt (Belt.next x (x.1 i)) i=0 := by simp [wt,weight,land,belongs,md]
  have old := wrong (i:=i) (x:=x) (by rw [belongs];exact ok.1.1.apart i)
  have := u i
  exact ⟨_,e,by omega⟩

#print axioms small_home
#print axioms lowering
end Geo.Basin.Tiny
