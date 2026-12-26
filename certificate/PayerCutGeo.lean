-- SPDX-License-Identifier: MIT
-- 在同一块多入口盘上验证单牌表的各项下界。过界位只看本步的两端，与历史无关。
import PayerCutColor
import PayerCutFold
open ClearRows Parking OptimalSearch OptimalSearch.Sliding Belt.Reversed
namespace Geo.Cut
open Comb Nest
set_option maxHeartbeats 1500000
variable {n k h q : Nat} {e : Int} {u v w z : XY} {f : Flow}

theorem blue_safe (core : central k h z) (step : Adj v z) (next : Adj w v) (link : blue k h v) :
    zone k h w := by
  unfold central at core
  unfold Adj at step next
  unfold blue at link
  unfold zone
  omega

theorem center_inside (core : central k h (localAt n z))
    (step : Adj v z) (link : blue k h (localAt n v)) : Inner (paint n k h) v := by
  intro w next
  rw [painted.mpr (blue_in link)]
  exact painted.mpr (blue_safe core (local_adj step) (local_adj (backwards next)) link)

theorem on_cycles (l : Loom n k h) : Works (paint n k h) (l.net v).pos v := by
  unfold Loom.net compose
  rcases l.p.move v with first|⟨ip,op,e1,_⟩
  · rw [first]
    dsimp only
    rcases l.s.move v with second|⟨iq,oq,e2,_⟩
    · rw [second]
      exact works_nil _ _
    exact works_one e2 ((painted.mpr (l.second_in oq)).trans (painted.mpr (l.second_in iq)).symm)
  rcases l.s.move (l.p.spin v).pos with second|⟨iq,oq,e2,_⟩
  · rw [second]
    exact works_one e1 ((painted.mpr (l.first_in op)).trans (painted.mpr (l.first_in ip)).symm)
  exact works_two e2 e1 (Ne.symm (l.no_return ip op iq oq e1))
    ((painted.mpr (l.second_in oq)).trans (painted.mpr (l.first_in op)).symm)
    ((painted.mpr (l.first_in op)).trans (painted.mpr (l.first_in ip)).symm)
    (center_inside (l.center op iq) e2 (l.blue_support _ oq))

theorem on_road (r : Road n k h e) : Works (paint n k h) (r.base v).pos v := by
  unfold Road.base
  rcases r.slice (Nat.zero_le _) r.last_bound v with idle|⟨i,_,hi,rfl,shift⟩
  · rw [idle]
    exact works_nil _ _
  rw [shift]
  have bound := r.last_bound
  have hi' : i+1<r.path.count := by omega
  exact works_one (r.edge hi') ((unpainted.mpr (r.outside hi')).trans
    (unpainted.mpr (r.outside (by omega : i<r.path.count))).symm)

theorem assembled (room : Room n k h e) (r : Road n k h e) (l : Loom n k h)
    (seal : Sealed e f) (v : XY) : Works (paint n k h) (f (send r l v)).pos v := by
  by_cases inside : region n k h v
  · rw [send_in r l inside,seal.1 _ (.inl (region_valid room (l.net_in inside)).2.2)]
    exact on_cycles l
  rw [send_out r l inside]
  rcases (r.base_metric v).2 with fixed0|⟨_,low⟩
  · rw [fixed0]
    by_cases up : v.1≤e
    · exact works_high room (seal.2 v up) up
    rw [seal.1 v (.inl (by omega))]
    exact works_nil _ _
  rw [seal.1 _ (.inl low)]
  exact on_road r

theorem located (room : Room n k h (edge q)) (r : Road n k h (edge q)) (l : Loom n k h)
    (seal : Sealed (edge q) f) :
    ∃ p : Number n, (rowGoal n).1 p=corner n 0 0 ∧
      Shielded n (paint n k h) p ((gate room r l).board (edge q,3) f) := by
  let v := corner n 0 0
  have mem : region n k h v := by
    have := room.enough
    simp only [v,region,corner,local_actual,zone,Comb.lower]
    omega
  obtain ⟨valid,away,_⟩ := region_valid room mem
  have positive : 0<n := by have := room.left;omega
  obtain ⟨p,place⟩ := (goal_full positive).2 v valid away
  have land : ((gate room r l).board (edge q,3) f).1 p=(l.net v).pos := by
    change (f (send r l ((rowGoal n).1 p))).pos=_
    rw [place,send_in r l mem,seal.1 _ (.inl (region_valid room (l.net_in mem)).2.2)]
  refine ⟨p,place,?_,?_,?_,?_,fun i => assembled room r l seal ((rowGoal n).1 i)⟩
  · rw [land]
    exact painted.mpr (l.net_in mem)
  · rw [land,place]
    dsimp only [v]
    rw [l.net_moves (Nat.zero_le _) room.enough]
    intro bad
    have same : Comb.lower 0 0=east 0 0 := actual_inj bad
    contradiction
  · apply unpainted.mpr
    intro inside
    have bad : edge q<edge q := (region_valid room inside).2.2
    omega
  apply unpainted.mpr
  intro bad
  exact (region_valid room bad).2.1 rfl

#print axioms blue_safe
#print axioms on_cycles
#print axioms on_road
#print axioms assembled
#print axioms located
end Geo.Cut
