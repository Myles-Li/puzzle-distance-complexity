-- SPDX-License-Identifier: MIT
-- 把常规 PDB 与行列换位试验放进同一份逐标签预算。后者要求真实收费步逐牌逐轴计数完全相等。
import PayerExchange
open Parking OptimalSearch OptimalSearch.Sliding Belt.Reversed OptimalSearch.AStar.Early
namespace Geo.Axis
variable {n b r k a q L : Nat} {x y u S : Normal n}
  {v w : List (Full (Number n))} {P : List (Number n)} {d : Bool}

def Exams (n r : Nat) (u : Normal n) (w : List (Full (Number n))) :=
  ∀ d P, P.length≤r → ∃ t,Replay n d P u t ∧ ∀ i, count i t=count i w

def Permitted (n b r : Nat) (x : Normal n) (k : Nat) :=
  score n x≤k ∧ ∃ w,w.length=k ∧ Covers project (rule n) b x (rowGoal n) w ∧
    AxisOK (inversions n (labels n) (rowGoal n)) (n-1) x w ∧ Exams n r x w

noncomputable def jointAll (n b r : Nat) (x : Normal n) :=
  minimum (Permitted n b r x)

theorem Permitted.budget (p : Permitted n b r x k) : Budget n b x k := by
  obtain ⟨_,w,len,cover,inv,_⟩ := p
  exact ⟨w,len,cover,inv⟩

theorem Replay.extend (p : Transcript n x y v) (rw : Replay n d P y w) :
    Replay n d P x (v++w) := by
  rcases rw with done|⟨i,X,Y,Z,W,h,j,t,miss,pair,first,mid,last,rfl⟩
  · exact .inl (p.join done)
  exact .inr ⟨i,X,Y,Z,W,v++h,j,t,miss,pair,p.join first,mid,last,by simp [List.append_assoc]⟩

theorem Exams.extend (p : Transcript n x y v) (e : Exams n r y w) :
    Exams n r x (v++w) := by
  intro d P small
  obtain ⟨t,run,eq⟩ := e d P small
  exact ⟨v++t,run.extend p,fun i => by rw [count_add,count_add,eq]⟩

theorem Permitted.extend (e : RealEdge n x y) (ok : Permitted n b r y k) :
    Permitted n b r x (k+1) := by
  obtain ⟨low,w,len,cover,inv,test⟩ := ok
  have first : score n x≤score n y+1 :=
    md_walk (clean_labels n) (complete_labels n) (.snoc .root e) (rowGoal n)
  obtain ⟨a,proj,axes⟩ := support_inversions n (clean_labels n) (rowGoal n) x y e
  let i : Parking.Sub [a.1] := ⟨a.1,by simp⟩
  have hit : x.1 a.1=y.2 := ((proj [a.1]).2.2.2.2.2.2 i).mpr (by simp [i,forget])
  have move : Action n x a y := ⟨e,hit,(proj []).2.2.2.2.1⟩
  have tr : Transcript n x y [a] := ⟨.snoc .root move,fun P => .snoc .root (proj P)⟩
  refine ⟨by omega,a::w,by simp [len],?_,?_,test.extend tr⟩
  · intro P small fresh
    obtain ⟨l,path,bound⟩ := cover P small fresh
    refine ⟨forget P a::l,Charged.cons (proj P) path,?_⟩
    intro tag
    simp only [List.map_cons,count]
    exact Nat.add_le_add_left (bound tag) _
  intro d
  rw [axisCount,Nat.mul_add]
  exact Nat.le_trans (axes d) (Nat.add_le_add_left (inv d) _)

theorem Permitted.follow (p : Walk (RealEdge n) x a y) (ok : Permitted n b r y k) :
    Permitted n b r x (a+k) := by
  induction p generalizing k with
  | root => rw [Nat.zero_add];exact ok
  | @snoc d u v _ e ih =>
    rw [show d+1+k=d+(k+1) by omega]
    exact ih (ok.extend e)

theorem paid_walk (p : Walk (RealEdge n) x a (rowGoal n)) (b r : Nat) :
    Permitted n b r x a := by
  have done : Permitted n b r (rowGoal n) 0 := by
    refine ⟨score_le .root,[],rfl,fun _ _ _ => ⟨[],.root,fun _ => Nat.le_refl _⟩,?_,?_⟩
    · intro d
      rw [at_target]
      exact Nat.zero_le _
    exact fun _ _ _ => ⟨[],.inl ⟨.root,fun _ => .root⟩,fun _ => rfl⟩
  exact done.follow p

theorem joint_equal (ok : Permitted n b r x (score n x)) : jointAll n b r x=score n x :=
  Nat.le_antisymm (minimum_le ok) (minimum_spec (P:=Permitted n b r x) ⟨_,ok⟩).1.1

theorem joint_consistent (b r : Nat) (e : RealEdge n x y)
    (path : Walk (RealEdge n) y k (rowGoal n)) : jointAll n b r x≤jointAll n b r y+1 :=
  minimum_le ((minimum_spec (P:=Permitted n b r y) ⟨_,paid_walk path b r⟩).1.extend e)

def Checkable (n b r L : Nat) (H : Normal n → Nat) :=
  Last (RealEdge n) (rowGoal n) H L ∧ ∀ x k, Permitted n b r x k → H x≤L*k

theorem Checkable.admissible {H : Normal n → Nat} (ok : Checkable n b r L H) :
    Admissible (RealEdge n) H L (rowGoal n) := fun _ _ p => ok.2 _ _ (paid_walk p b r)

theorem joint_check (n b r : Nat) : Checkable n b r 1 (jointAll n b r) := by
  refine ⟨?_,fun _ _ ok => by rw [Nat.one_mul];exact minimum_le ok⟩
  intro x _ e
  have p : Walk (RealEdge n) x 1 (rowGoal n) := .snoc .root e
  have ok := paid_walk p b r
  have eq := score_positive x e
  rw [←eq] at ok
  exact (joint_equal ok).trans eq

theorem Reinforced.all {H : Normal n → Nat} (ok : Reinforced n b L H) (r : Nat) :
    Checkable n b r L H :=
  ⟨ok.1,fun x k p => ok.2 x k p.budget p.1⟩

#print axioms Exams.extend
#print axioms Permitted.extend
#print axioms paid_walk
#print axioms joint_equal
#print axioms joint_consistent
#print axioms joint_check
-- MARKER
end Geo.Axis
