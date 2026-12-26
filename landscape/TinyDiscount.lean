/-
SPDX-License-Identifier: MIT
折扣为 c/L 步的估价。对普通出队 A*，只要 0<c<2L 就覆盖全部最短路区间且无其他盘。
对 IDA*，达到最优解长前最后一次失败在 L·最优解长−min(L,c)，并且搜索树大小固定。
-/
import TinyThird
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
open Geo.Basin.Mark
namespace Geo.Basin.Tiny
set_option maxHeartbeats 1350000
variable {n k l r p R : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}
open Near OptimalSearch.IDAStar OptimalSearch.AStar.Tie
variable {scale c0 : Nat} {next : Normal n → List (Normal n)} {prune : Bool}

noncomputable def estimate (n scale c0 : Nat) :=
  discount (RealEdge n) (rowGoal n) scale c0

theorem graph_discount (big : 3≤n) (pos : 0<scale)
    (cut : 0<c0) (small : c0<scale*2)
    {st : AStar.State (Normal n)} {v : AStar.Node (Normal n)}
    (tr : AStar.PrefixRun (adjacent n) (estimate n scale c0) scale (tiny n) (rowGoal n) k st)
    (least : AStar.Minimum (estimate n scale c0) scale st.queue v)
    (goal : v.x=rowGoal n) :
    k+1=boards n ∧ Distinct (st.history.map AStar.Node.x) ∧
    ∀ x, x∈st.history.map AStar.Node.x ↔ Interval x ∧ x≠rowGoal n := by
  have opt := exact_solution big
  have cap := cheap (RealEdge n) (rowGoal n) pos cut
  have near := discount_close (RealEdge n) (tiny n) (rowGoal n) small
  have stop := AStar.popped_above (AStar.run_inv (standard_edges n) tr) opt.2 least goal
  exact precise_astar big pos (cap.route opt) near cap.admissible tr stop

theorem last_rounds (big : 3≤n) (pos : 0<scale)
    (enum : Enumerates (RealEdge n) next) (fresh : ∀ x, Distinct (next x))
    (cut : 0<c0) (small : c0<scale*2) (prune : Bool) :
    ∃ old w l,
    IDAStar.trial next (estimate n scale c0) scale (tiny n) (rowGoal n) prune
      (scale*(4*n-4)-min scale c0)=.failed (some (scale*(4*n-4))) old ∧
    IDAStar.trial next (estimate n scale c0) scale (tiny n) (rowGoal n) prune
      (scale*(4*n-4))=.solved w l ∧
    old.length=prefixes n ∧ cardinal (old.map Frame.x)+1=boards n ∧
    Perfect.Route (RealEdge n) (root (tiny n)) l w ∧
    w.x=rowGoal n ∧ w.g=4*n-4 ∧ l.length=4*n-4 ∧ Distinct (l.map Frame.x) := by
  have opt := exact_solution big
  have ret := returns_of_reverse (fun _ _ e => edge_rev e) opt.1
  have cap := cheap (RealEdge n) (rowGoal n) pos cut
  have near := discount_close (RealEdge n) (tiny n) (rowGoal n) small
  have high := Nat.mul_pos pos (show 0<2*D n+4 by omega)
  obtain ⟨j,old,bad,up,kind⟩ := fail_under (T:=scale*(2*D n+4)-min scale c0)
    enum ret opt pos (two_gap opt) cut small (by omega) (by omega) prune
  rw [show j=scale*(2*D n+4) by omega] at bad
  have raw := raw_count big pos enum fresh (cap.route opt) near bad
  have all := first_set enum ret pos (two_gap opt) near (cap.route opt) bad
  have count : cardinal (old.map Frame.x)+1=boards n := by
    apply omit_goal big (dedup_distinct _)
    intro x
    rw [mem_dedup]
    exact all x
  have beginRoute : Perfect.Good (RealEdge n) (tiny n) (root (tiny n)) :=
    ⟨.root,fun _ m => by cases m⟩
  have valid : Perfect.Fits (RealEdge n) (rowGoal n) (2*D n+4) (root (tiny n)) :=
    ⟨_,opt.1,Nat.zero_add _⟩
  have room : 2*D n+4<(root (tiny n)).g+(scale*(2*D n+4)+1) := by
    have := Nat.mul_le_mul_right (2*D n+4) pos
    simp only [Nat.one_mul] at this
    omega
  obtain ⟨w,l,done,path,goal,len⟩ := Near.direct enum ret opt (two_gap opt) near
    cap.admissible prune _ room beginRoute valid
  have size : l.length=2*D n+4 := by
    have h := path.size
    rw [len] at h
    simpa [root] using h
  have clean := path.unique beginRoute.1 (by rw [goal,len]; exact opt.2)
  rw [show 4*n-4=2*D n+4 by unfold D;omega]
  exact ⟨old,w,l,bad,done,raw,count,path,goal,len,size,clean⟩

theorem opening (big : 3≤n) (scale c0 : Nat) :
    estimate n scale c0 (tiny n)=scale*(4*n-4)-c0 := by
  rw [estimate,price (exact_solution big),show 4*n-4=2*D n+4 by unfold D;omega]

#print axioms graph_discount
#print axioms last_rounds
end Geo.Basin.Tiny

