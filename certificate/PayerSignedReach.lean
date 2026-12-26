-- SPDX-License-Identifier: MIT
-- 从右下目标出发，先绕开指定牌，把空格走到它给定轴上的一个邻格。
-- 用这条连接路把每个有效价签的两步往返接到目标，排除任何有限查表值下的负往返。
import PayerSignedSearch
open ClearRows Parking OptimalSearch OptimalSearch.Sliding OptimalSearch.Sliding.Hard Belt.Reversed
namespace Geo.Drift
open Wind Axis
set_option maxHeartbeats 1200000
variable {n k : Nat} {i : Number n} {x y : Normal n} {p q : XY}

abbrev home (i : Number n) := (rowGoal n).1 i
def Reach (i : Number n) (p : XY) :=
  ∃ x : Normal n, Filled n x ∧ x.2=p ∧ x.1 i=home i ∧
    ∃ k,Walk (RealEdge n) (rowGoal n) k x

theorem advance_one (r : Reach i p) (hq : InBoard n q) (edge : Adj p q) (away : q≠home i) :
    Reach i q := by
  obtain ⟨x,full,rfl,atI,k,path⟩ := r
  have diff : q≠x.2 := by intro eq; subst q; unfold Adj at edge;omega
  let y : Normal n := (scatter x.1 x.2 q,q)
  have e : RealEdge n x y := ⟨full.1,hq,edge,rfl,full.2 _ hq diff⟩
  exact ⟨y,advance full e,rfl,by simp [y,scatter,atI,Ne.symm away],_,path.snoc e⟩

theorem rectangle (big : 2≤n) (hp : InBoard n p)
    (se : (home i).1<p.1 ∨ (home i).2<p.2) : Reach i p := by
  have aux (k : Nat) (p : XY) (hp : InBoard n p) (se : (home i).1<p.1 ∨ (home i).2<p.2)
      (enough : 2*(n:Int)≤p.1+p.2+k) : Reach i p := by
    induction k generalizing p with
    | zero =>
      unfold InBoard at hp
      have eq : p=((n:Int),(n:Int)) := Prod.ext (by simp;omega) (by simp;omega)
      exact ⟨rowGoal n,goal_full (by omega),eq.symm,rfl,0,.root⟩
    | succ k ih =>
      have away : p≠home i := by intro e;rw [e] at se;omega
      unfold InBoard at hp
      by_cases endx : p.1=(n:Int)
      · by_cases endy : p.2=(n:Int)
        · have eq : p=((n:Int),(n:Int)) := Prod.ext endx endy
          exact ⟨rowGoal n,goal_full (by omega),eq.symm,rfl,0,.root⟩
        have h := ih (p.1,p.2+1) (by simp [InBoard];omega) (by simp;omega) (by simp;omega)
        exact advance_one h hp (by simp [Adj]) away
      have h := ih (p.1+1,p.2) (by simp [InBoard];omega) (by simp;omega) (by simp;omega)
      exact advance_one h hp (by simp [Adj]) away
  exact aux (2*n) p hp se (by unfold InBoard at hp; omega)

theorem near (big : 2≤n) (i : Number n) (d : Bool) :
    ∃ p, Reach i p ∧ Adj p (home i) ∧ vertical p (home i)=d := by
  have hp : InBoard n (home i) := (goal_full (by omega)).1.labeled _
  have ne : home i≠((n:Int),(n:Int)) := (goal_full (by omega)).1.apart _
  have limit : (home i).1≠n ∨ (home i).2≠n := by
    by_cases eq : (home i).1=n
    · exact .inr (fun eq' => ne (Prod.ext eq eq'))
    exact .inl eq
  unfold InBoard at hp
  cases d with
  | false =>
    by_cases e : (home i).2=n
    · have h : Reach i ((home i).1+1,(home i).2-1) :=
        rectangle big (by simp [InBoard];omega) (by simp;omega)
      refine ⟨((home i).1,(home i).2-1),advance_one h ?_ ?_ ?_,?_,?_⟩
      · simp [InBoard];omega
      · simp [Adj]
      · intro eq;have := congrArg Prod.snd eq;simp at this;omega
      · simp [Adj]
      · simp [vertical]
    exact ⟨((home i).1,(home i).2+1),rectangle big (by simp [InBoard];omega) (by simp;omega),
      by simp [Adj],by simp [vertical]⟩
  | true =>
    by_cases e : (home i).1=n
    · have h : Reach i ((home i).1-1,(home i).2+1) :=
        rectangle big (by simp [InBoard];omega) (by simp;omega)
      refine ⟨((home i).1-1,(home i).2),advance_one h ?_ ?_ ?_,?_,?_⟩
      · simp [InBoard];omega
      · simp [Adj]
      · intro eq;have := congrArg Prod.fst eq;simp at this;omega
      · simp [Adj]
      · simp [vertical];omega
    exact ⟨((home i).1+1,(home i).2),rectangle big (by simp [InBoard];omega) (by simp;omega),
      by simp [Adj],by simp [vertical];omega⟩

theorem flip (edge : Adj p q) : direction q p=!(direction p q) := by
  unfold Adj at edge
  by_cases c : p.1<q.1 ∨ p.2<q.2
  · have h : ¬(q.1<p.1 ∨ q.2<p.2) := by omega
    simp [direction,c,h]
  have h : q.1<p.1 ∨ q.2<p.2 := by omega
  simp [direction,c,h]

theorem round (big : 2≤n) (i : Number n) (d : Bool) :
    ∃ (x y : Normal n) (k : Nat),Walk (RealEdge n) (rowGoal n) k x ∧
      Action n x (i,d) y ∧ Action n y (i,d) x := by
  obtain ⟨p,⟨x,full,rfl,eq,k,w⟩,edge,v⟩ := near big i d
  let y : Normal n := (scatter x.1 x.2 (home i),home i)
  have e : RealEdge n x y := ⟨full.1,(goal_full (n:=n) (by omega)).1.labeled i,edge,rfl,⟨i,eq⟩⟩
  refine ⟨x,y,k,w,⟨e,eq,v.symm⟩,edge_rev e,?_,?_⟩
  · simp [y,scatter,eq]
  change d=vertical (home i) x.2
  rw [←v]
  simp [vertical,ne_comm]

#print axioms rectangle
#print axioms near
#print axioms round
end Geo.Drift
