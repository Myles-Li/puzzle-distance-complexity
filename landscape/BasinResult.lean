/-
SPDX-License-Identifier: MIT
固定目标为行序盘，固定目标函数为有编号块的曼哈顿和。
同一起点沿严格下降的真实滑步，能抵达阶乘个不同严格局部极小盘。
各停点的局部最小性覆盖线性半径，任意脱困路线要先爬升线性高度。
-/
import BasinCount
open ClearRows Parking OptimalSearch Belt.Reversed Geo.Nest OptimalSearch.Sliding.Hard
namespace Geo.Basin
set_option maxHeartbeats 1250000
variable {n q b m k d R : Nat} {S x y : Normal n}

theorem local_ball (ok : Filled n x) (a : topClear n m x)
    (p : Walk (RealEdge n) x k y) (small : k<2*(m-1)) (diff : y≠x) :
    score n x<score n y := by
  rcases split_at_high (ceiling n m x) p with cheap|⟨v,i,j,pre,post,eq,high⟩
  · exact strictly_higher ok a cheap diff
  have l := md_walk (clean_labels n) (complete_labels n) (reverse_path pre) (rowGoal n)
  have r := md_walk (clean_labels n) (complete_labels n) post (rowGoal n)
  unfold ceiling at high
  unfold score at *
  omega

theorem Falls.shortest (f : Falls n S k x) : Exact (RealEdge n) S x k := by
  obtain ⟨p,eq⟩ := f.path
  refine ⟨p,?_⟩
  intro j q
  have := md_walk (clean_labels n) (complete_labels n) q (rowGoal n)
  unfold score at *
  omega

structure Trap (n R d : Nat) (S x : Normal n) : Prop where
  reachable : Arrive n (rowGoal n) x
  corner : x.2=(1,1)
  unsolved : x≠rowGoal n
  value : d≤score n x
  descent : ∃ k, 0<k ∧ Falls n S k x ∧ Exact (RealEdge n) S x k
  uphill : ∀ y, RealEdge n x y → score n y=score n x+1
  neighborhood : ∀ y k, Walk (RealEdge n) x k y → k<2*R → y≠x → score n x<score n y
  isolation : ∀ y k, Under n (score n x+R) x k y → y≠x → score n x<score n y
  escape_cost : ∀ y k, score n y<score n x → Walk (RealEdge n) x k y →
    2*R+score n x≤k+score n y
  true_cost : ∀ k, Walk (RealEdge n) x k (rowGoal n) → score n x+2*R≤k

def Separated (n R : Nat) (x y : Normal n) :=
  (∀ k, ¬Under n (max (score n x) (score n y)+R) x k y) ∧
  (∀ k, Walk (RealEdge n) x k y →
    2*R+2*max (score n x) (score n y) ≤ k+score n x+score n y)

def Landscape (n R d N : Nat) :=
  ∃ S : Normal n, Arrive n (rowGoal n) S ∧ ∃ Y : Fin N → Normal n,
    (∀ i j, Y i=Y j → i=j) ∧ (∀ i, Trap n R d S (Y i)) ∧
    ∀ i j, i≠j → Separated n R (Y i) (Y j)


theorem trap (room : 3≤m) (start : Arrive n (rowGoal n) S) (other : S.2≠(1,1))
    (ok : Filled n x) (a : topClear n m x) (size : 0<d) (high : d≤score n x)
    (f : Falls n S k x) : Trap n (m-1) d S x := by
  have gt : score n (rowGoal n)<score n x := by rw [zero_score]; omega
  have diff : x≠rowGoal n := by intro eq; rw [eq] at gt; omega
  have pos : 0<k := by
    cases f with
    | start => exact False.elim (other a.1)
    | move => exact Nat.succ_pos _
  refine ⟨start.join ⟨ok,k,f.path.1⟩,a.1,diff,high,⟨k,pos,f,f.shortest⟩,
    fun _ e => local_min room ok a e,
    fun _ _ p => local_ball ok a p,fun _ _ p => strictly_higher ok a p,
    fun _ _ small => (escape ok a small).2 _,?_⟩
  intro j p
  have bound := (escape ok a gt).2 j p
  rw [zero_score] at bound
  omega

theorem landscape (two : 2≤q) (fit : 256*q≤n)
    (below : 1≤b) (room : edge (b+q)<n) :
    Landscape n (8*b-1) (depth q) (multiplicity q) := by
  obtain ⟨S,start,blank,Y,inj,reach⟩ := common_origin two fit room
  have long := depth_long two
  have other : S.2≠(1,1) := by rw [blank]; simp
  refine ⟨S,start,Y,inj,?_,?_⟩
  · intro i
    obtain ⟨ok,clear,score,_,path⟩ := reach i
    exact trap (by omega) start other ok clear (by omega) score path
  intro i j ne
  exact separate (reach i).1 (reach j).1 (reach i).2.1 (reach j).2.1
    (fun eq => ne (inj i j eq))

def buffer (n : Nat) := (n-2)/8 - n/256
def barrier (n : Nat) := 8*buffer n-1

theorem many_local_minima (big : 512≤n) :
    let q := n/256
    let N := multiplicity q
    let R := barrier n
    0<N ∧ 2^(inputBits n)≤N^6193152 ∧ 15*n≤16*R ∧
    Landscape n R (q*q*(4*q+2)) N := by
  have two : 2≤n/256 := by omega
  have fit : 256*(n/256)≤n := by omega
  have below : 1≤buffer n := by unfold buffer; omega
  have room : edge (buffer n+n/256)<(n:Int) := by unfold edge buffer; omega
  have large : 15*n≤16*barrier n := by unfold barrier buffer; omega
  exact ⟨positive _,bit_growth big,large,landscape two fit below room⟩

#print axioms many_local_minima
#print axioms trap
#print axioms local_ball
end Geo.Basin
