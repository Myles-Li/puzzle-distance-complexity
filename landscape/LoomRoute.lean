/-
SPDX-License-Identifier: MIT
沿第一列进出下层。下层可能改变很多标签的位置，因此返回时不能直接
倒放旧盘面。这里逐步证明任意固定第一列的变换可与各次回程交换相容。
-/
import RelativeRotate
import LoomBand
open Belt ClearRows Parking OptimalSearch
namespace Loom.Route
set_option maxHeartbeats 1100000
variable {T : Type} {d : Data T} {n l m f g : Nat} {x y u v : Box T}
  {a : Int} {F : XY → XY}

theorem solid (p : PathCost d x y l f) : Solid d.n y := by
  obtain ⟨_,_,_,_,ok⟩ := p
  exact ok

theorem still (d : Data T) (ok : Solid d.n x) : PathCost d x x 0 0 :=
  ⟨0,by decide,.root,by omega,ok⟩

theorem chain {L H : Nat} (p : PathCost d x y l f) (q : PathCost d y u m g)
    (lo : L≤l+m) (cost : f+g≤H) : PathCost d x u L H := by
  obtain ⟨s,hs,first,cf,_⟩ := p
  obtain ⟨t,ht,second,cg,ok⟩ := q
  exact ⟨s+t,by omega,first.join second,by omega,ok⟩

theorem descent (ok : Solid d.n x) (blank : x.2=(a,1)) (room : a+(m:Int)≤d.n) :
    PathCost d x (descend x a m) 0 (2*m) := by
  have paid := down (d:=d) ok blank room
  obtain ⟨k,_,walk,fee⟩ := paid.path
  exact ⟨k,Nat.zero_le _,walk,fee,paid.solid⟩

def Mapped (F : XY → XY) (x u : Box T) := u.2=x.2 ∧ ∀ i, u.1 i=F (x.1 i)
def Column (F : XY → XY) := ∀ z : XY, z.2=1 → F z=z

-- 不要求 F 在任意无效坐标上单射。有牌的格只要使用满盘的唯一性即可。
theorem lift_edge (col : Column F) (orig : RealEdge n x y)
    (sx : x.2.2=1) (sy : y.2.2=1) (ok : Solid n u) (map : Mapped F x u) :
    ∃ v, RealEdge n u v ∧ Solid n v ∧ Mapped F y v := by
  obtain ⟨_,inside,near,move,i,atY⟩ := orig
  have hit : u.1 i=y.2 := by rw [map.2,atY,col _ sy]
  have step : Adj u.2 y.2 := map.1.symm ▸ near
  obtain ⟨e,full⟩ := ok.take inside step
  refine ⟨_,e,full,rfl,?_⟩
  intro j
  change scatter u.1 u.2 y.2 j = F (y.1 j)
  rw [move]
  by_cases here : x.1 j=y.2
  · have atU : u.1 j=y.2 := by rw [map.2,here,col _ sy]
    simp only [scatter,if_pos here,if_pos atU,col _ sx,map.1]
  · have notU : u.1 j≠y.2 := by
      intro same
      exact here ((ok.1.unique _ _ (same.trans hit.symm)).symm ▸ atY)
    simp only [scatter,if_neg here,if_neg notU]
    exact map.2 j

theorem climb (col : Column F) (ok : Solid n x) (blank : x.2=(a,1)) (room : a+(m:Int)≤n)
    (full : Solid n u) (map : Mapped F (descend x a m) u) :
    ∃ v, Walk (RealEdge n) u m v ∧ Solid n v ∧ Mapped F x v := by
  induction m generalizing u with
  | zero => exact ⟨u,.root,full,map⟩
  | succ m ih =>
    have low := ok.1.blank
    rw [blank] at low
    simp only [InBoard] at low
    have ready : ∀ j : Nat, a+(j:Int)≤n → Solid n (descend x a j) := by
      intro j endp
      induction j with
      | zero => exact ok
      | succ j hj =>
        rw [descend]
        exact ((hj (by omega)).take (by simp only [InBoard]; omega)
          (by rw [down_blank blank]; simp [Adj])).2
    have e : RealEdge n (descend x a m) (descend x a (m+1)) := by
      rw [descend]
      exact ((ready m (by omega)).take (by simp only [InBoard]; omega)
        (by rw [down_blank blank]; simp [Adj])).1
    obtain ⟨w,first,good,matchW⟩ := lift_edge col (edge_rev e)
      (by rw [down_blank blank]) (by rw [down_blank blank]) full map
    obtain ⟨v,rest,done,fin⟩ := ih (by omega) good matchW
    exact ⟨v,Walk.cons first rest,done,fin⟩

theorem return_cost (col : Column F) (ok : Solid d.n x) (blank : x.2=(a,1))
    (room : a+(m:Int)≤d.n) (full : Solid d.n u) (map : Mapped F (descend x a m) u) :
    ∃ v, PathCost d u v 0 (2*m) ∧ Mapped F x v := by
  obtain ⟨v,w,valid,done⟩ := climb col ok blank room full map
  have bound := Belt.Reversed.pot_walk d w
  exact ⟨v,⟨m,Nat.zero_le _,w,by omega,valid⟩,done⟩

#print axioms lift_edge
#print axioms return_cost
end Loom.Route
