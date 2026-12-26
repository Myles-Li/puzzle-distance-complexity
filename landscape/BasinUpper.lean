/-
SPDX-License-Identifier: MIT
任意有解标准盘的全程能垒上界。空格先就位，随后每两次归位用真实滑步实现。
每段两端的曼哈顿和不增，段内起伏不超过该段长度的一半。
-/
import BasinSort
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin
set_option maxHeartbeats 1200000
variable {n k l cap : Nat} {x y z : Normal n}

theorem Under.join (p : Under n cap x k y) (q : Under n cap y l z) : Under n cap x (k+l) z := by
  induction q with
  | start => exact p
  | step _ e cheap ih => exact .step ih e cheap

theorem Under.weaken (p : Under n cap x k y) {C : Nat} (high : cap≤C) : Under n C x k y := by
  induction p with
  | start cheap => exact .start (by omega)
  | step _ e cheap ih => exact .step ih e (by omega)

theorem segment (p : Walk (RealEdge n) x k y) (cheap : score n y≤score n x) (short : k≤5632*n) :
    Under n (score n x+2816*n+1) x k y := by
  rcases split_at_high (score n x+2816*n+1) p with good|⟨v,i,j,left,right,len,high⟩
  · exact good
  have a := md_walk (clean_labels n) (complete_labels n) (reverse_path left) (rowGoal n)
  have b := md_walk (clean_labels n) (complete_labels n) right (rowGoal n)
  unfold score at *
  omega

theorem anchored (large : 5≤n) (ok : Filled n x) (blank : x.2=(rowGoal n).2)
    {items : List (Number n)} (mem : support x items)
    (sol : ∃ k, Walk (RealEdge n) x k (rowGoal n)) :
    ∃ j, j≤2816*n*items.length ∧ Under n (score n x+2816*n+1) x j (rowGoal n) := by
  generalize len : items.length=size
  induction size using Nat.strongInductionOn generalizing items x with
  | ind size ih =>
    by_cases solved : x=rowGoal n
    · subst x
      exact ⟨0,Nat.zero_le _,.start (by omega)⟩
    obtain ⟨y,r,k,oy,same,cheap,sub,less,short,p⟩ := improve_pair large ok blank mem solved sol
    obtain ⟨m,route⟩ := sol
    obtain ⟨j,cost,q⟩ := ih r.length (by omega) oy (same.trans blank) sub
      ⟨_,(reverse_path p).join route⟩ rfl
    have h := Nat.mul_le_mul_left (2816*n) (show r.length+2≤size by omega)
    rw [Nat.mul_add,Nat.mul_two] at h
    exact ⟨k+j,by omega,(segment p cheap short).join (q.weaken (by omega))⟩


theorem closer (ok : InBoard n x.2) (ne : x.2≠((n:Int),(n:Int))) :
    ∃ v, InBoard n v ∧ Adj x.2 v ∧ md v (n,n)+1=md x.2 (n,n) := by
  unfold InBoard at ok
  by_cases low : x.2.1<n
  · refine ⟨(x.2.1+1,x.2.2),?_,Or.inr ⟨rfl,Or.inl rfl⟩,?_⟩
    all_goals simp only [InBoard,md]; omega
  have left : x.2.2<n := by
    apply Classical.byContradiction
    intro h
    exact ne (Prod.ext (by omega) (by omega))
  refine ⟨(x.2.1,x.2.2+1),?_,Or.inl ⟨rfl,Or.inl rfl⟩,?_⟩
  all_goals simp only [InBoard,md]; omega

theorem home_blank (ok : Filled n x) :
    ∃ y, Filled n y ∧ y.2=(rowGoal n).2 ∧
      Walk (RealEdge n) x (md x.2 (n,n)) y := by
  generalize len : md x.2 (n,n)=j
  induction j generalizing x with
  | zero =>
    have eq : x.2=((n:Int),(n:Int)) := by
      unfold md at len
      exact Prod.ext (by omega) (by omega)
    exact ⟨x,ok,eq,.root⟩
  | succ j ih =>
    have ne : x.2≠((n:Int),(n:Int)) := by
      intro e
      rw [e] at len
      simp [md] at len
    obtain ⟨v,valid,near,cost⟩ := closer ok.1.blank ne
    have off : v≠x.2 := by intro e; rw [e] at cost; omega
    let w : Normal n := (scatter x.1 x.2 v,v)
    have step : RealEdge n x w := ⟨ok.1,valid,near,rfl,ok.2 _ valid off⟩
    obtain ⟨y,full,blank,path⟩ := ih (advance ok step) (show md v (n,n)=j by omega)
    exact ⟨y,full,blank,Walk.cons step path⟩

theorem short_entry (p : Walk (RealEdge n) x k y) (short : k≤2*n) :
    Under n (score n x+2*n+1) x k y := by
  rcases split_at_high (score n x+2*n+1) p with good|⟨v,i,j,left,_,len,high⟩
  · exact good
  have a := md_walk (clean_labels n) (complete_labels n) (reverse_path left) (rowGoal n)
  unfold score at *
  omega

theorem universal (large : 5≤n) (ok : Filled n x)
    (sol : ∃ k, Walk (RealEdge n) x k (rowGoal n)) :
    ∃ j, j≤2*n+2816*n*(n*n-1) ∧ Under n (score n x+2818*n+1) x j (rowGoal n) := by
  obtain ⟨y,good,home,p⟩ := home_blank ok
  obtain ⟨k,route⟩ := sol
  have all : support y (labels n) := fun i _ => complete_labels n i
  obtain ⟨j,cost,q⟩ := anchored large good home all ⟨_,(reverse_path p).join route⟩
  rw [labels,Belt.index_size] at cost
  have small : md x.2 (n,n)≤2*n := by
    have a := ok.1.blank
    simp only [InBoard,md] at a ⊢
    omega
  have low : score n y≤score n x+md x.2 (n,n) :=
    md_walk (clean_labels n) (complete_labels n) (reverse_path p) (rowGoal n)
  exact ⟨md x.2 (n,n)+j,by omega,
    ((short_entry p small).weaken (by omega)).join (q.weaken (by omega))⟩

#print axioms universal
end Geo.Basin
