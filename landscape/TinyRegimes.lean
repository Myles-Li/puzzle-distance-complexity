/-
SPDX-License-Identifier: MIT
将每轮试探拼接回 IDA* 的真实反复加深程序。第一轮阈值由根估价确定。
日志只存离成功最近的失败轮，所以三轮时另行给出首轮日志和它的精确展开数。
-/
import TinyDiscount
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
open Geo.Basin.Mark
namespace Geo.Basin.Tiny
set_option maxHeartbeats 1350000
variable {n k l r p R : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}
open Near OptimalSearch.IDAStar OptimalSearch.AStar.Tie
variable {scale c0 : Nat} {next : Normal n → List (Normal n)}

theorem two_rounds (big : 3≤n) (pos : 0<scale)
    (enum : Enumerates (RealEdge n) next) (fresh : ∀ x, Distinct (next x))
    (cut : 0<c0) (small : c0≤scale) (prune : Bool) (fuel : Nat) :
    ∃ old w l,
    IDAStar.run next (estimate n scale c0) scale (tiny n) (rowGoal n) prune (fuel+2)=
      some ⟨w,scale*(4*n-4),some ⟨scale*(4*n-4)-c0,old⟩,l⟩ ∧
    IDAStar.run next (estimate n scale c0) scale (tiny n) (rowGoal n) prune 1=none ∧
    old.length=prefixes n ∧ cardinal (old.map Frame.x)+1=boards n ∧
    Perfect.Route (RealEdge n) (root (tiny n)) l w ∧
    w.x=rowGoal n ∧ w.g=4*n-4 ∧ l.length=4*n-4 ∧ Distinct (l.map Frame.x) := by
  obtain ⟨old,w,l,bad,done,rest⟩ := last_rounds big pos enum fresh cut (by omega) prune
  rw [Nat.min_eq_right small] at bad
  refine ⟨old,w,l,?_,?_,rest⟩
  all_goals simp only [IDAStar.run,opening big,iterate,bad,done]

theorem three_rounds (big : 3≤n) (pos : 0<scale)
    (enum : Enumerates (RealEdge n) next) (fresh : ∀ x, Distinct (next x))
    (large : scale<c0) (small : c0<scale*2) (prune : Bool) (fuel : Nat) :
    ∃ first old w l,
    IDAStar.run next (estimate n scale c0) scale (tiny n) (rowGoal n) prune (fuel+3)=
      some ⟨w,scale*(4*n-4),some ⟨scale*(4*n-4)-scale,old⟩,l⟩ ∧
    IDAStar.run next (estimate n scale c0) scale (tiny n) (rowGoal n) prune 2=none ∧
    IDAStar.trial next (estimate n scale c0) scale (tiny n) (rowGoal n) prune
      (scale*(4*n-4)-c0)=.failed (some (scale*(4*n-4)-scale)) first ∧
    first.length=shortCount n ∧ cardinal (first.map Frame.x)+3=boards n ∧
    old.length=prefixes n ∧ cardinal (old.map Frame.x)+1=boards n ∧
    Perfect.Route (RealEdge n) (root (tiny n)) l w ∧
    w.x=rowGoal n ∧ w.g=4*n-4 ∧ l.length=4*n-4 ∧ Distinct (l.map Frame.x) := by
  obtain ⟨old,w,l,bad,done,rest⟩ := last_rounds big pos enum fresh (show 0<c0 by omega) small prune
  rw [Nat.min_eq_left (by omega)] at bad
  have opt := exact_solution big
  have ret := returns_of_reverse (fun _ _ e => edge_rev e) opt.1
  obtain ⟨first,low⟩ := Near.skip_round enum ret opt pos (two_gap opt) large small (by omega) prune
  obtain ⟨size,distinct⟩ := early_size big pos enum fresh large small low
  rw [show 2*D n+4=4*n-4 by unfold D;omega] at low
  have start : IDAStar.trial next (estimate n scale c0) scale (tiny n) (rowGoal n) prune
      (scale*(4*n-4)-c0)=.failed (some (scale*(4*n-4)-scale)) first := low
  refine ⟨first,old,w,l,?_,?_,start,size,distinct,rest⟩
  all_goals simp only [IDAStar.run,opening big,iterate,start,bad,done]

#print axioms two_rounds
#print axioms three_rounds
end Geo.Basin.Tiny

namespace Geo.Basin.Tiny
open Near OptimalSearch.IDAStar OptimalSearch.AStar.Tie
set_option maxHeartbeats 1350000

-- 对指定五阶三循环盘，无须生成任何其他五阶问题。
theorem five_discount {scale c0 : Nat} (pos : 0<scale)
    (cut : 0<c0) (small : c0<scale*2) (prune : Bool) (fuel : Nat) :
    (c0≤scale → ∃ old w l,
      IDAStar.run (adjacent 5) (estimate 5 scale c0) scale (tiny 5) (rowGoal 5) prune (fuel+2)=
        some ⟨w,scale*16,some ⟨scale*16-c0,old⟩,l⟩ ∧
      old.length=249 ∧ cardinal (old.map Frame.x)=197 ∧
      w.x=rowGoal 5 ∧ w.g=16 ∧ l.length=16 ∧ old.length+l.length=265) ∧
    (scale<c0 → ∃ first old w l,
      IDAStar.run (adjacent 5) (estimate 5 scale c0) scale (tiny 5) (rowGoal 5) prune (fuel+3)=
        some ⟨w,scale*16,some ⟨scale*16-scale,old⟩,l⟩ ∧
      IDAStar.trial (adjacent 5) (estimate 5 scale c0) scale (tiny 5) (rowGoal 5) prune
        (scale*16-c0)=.failed (some (scale*16-scale)) first ∧
      first.length=229 ∧ cardinal (first.map Frame.x)=195 ∧
      old.length=249 ∧ cardinal (old.map Frame.x)=197 ∧
      w.x=rowGoal 5 ∧ w.g=16 ∧ l.length=16 ∧ first.length+old.length+l.length=494) := by
  have a : prefixes 5=249 := by simp [prefixes,D,peaks,arms,lane]
  have b : boards 5=198 := by simp [boards,peaks,arms,lane]
  have c : shortCount 5=229 := by simp [shortCount,D,peaks,arms,lane]
  constructor
  · intro short
    obtain ⟨old,w,l,go,_,k,d,_,goal,cost,size,_⟩ :=
      two_rounds (n:=5) (by decide) pos (standard_edges 5) adjacent_clean cut short prune fuel
    exact ⟨old,w,l,go,k.trans a,by omega,goal,cost,size,by omega⟩
  intro delay
  obtain ⟨first,old,w,l,go,_,start,early,e,k,d,_,goal,cost,size,_⟩ :=
    three_rounds (n:=5) (by decide) pos (standard_edges 5) adjacent_clean delay small prune fuel
  exact ⟨first,old,w,l,go,start,early.trans c,by omega,k.trans a,by omega,goal,cost,size,by omega⟩

#print axioms five_discount
end Geo.Basin.Tiny
