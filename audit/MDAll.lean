-- SPDX-License-Identifier: MIT
-- 所有可解标准盘，不要求起点属于任何指定的困难族。P 完全由真实滑步上升计数定义。
import MDMetric
import MDCheck
import MDIterate
import RelativeSearch
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open ClearRows Parking OptimalSearch OptimalSearch.MD Belt.Reversed Geo
namespace StandardMD
variable {n r D k : Nat} {S X Y : Normal n}

-- A* 可以任意破平局，先取最小键。固定实现 run 也确实会到达这样的终点。
def AStarResult (S : Normal n) (D r : Nat) :=
  let next := adjacent n
  let h := score n
  let t := rowGoal n
  let E := RealEdge (T:=Number n) n
  (∃ fuel st u j, AStar.run next h 1 t fuel (AStar.init S)=some (st,u) ∧
    AStar.PrefixRun next h 1 S t j st ∧ AStar.Minimum h 1 st.queue u ∧ u.x=t) ∧
  (∀ j st u, AStar.PrefixRun next h 1 S t j st →
    AStar.Minimum h 1 st.queue u → u.x=t → BeforeBound E next h S t D r st) ∧
  (∀ j st, Cut next h S t D j st →
    Logs (P S r) (st.history.map AStar.Node.x) ∧
    Distinct (st.history.map AStar.Node.x) ∧ st.history.length=j) ∧
  (∃ fuel st, AStar.check next h 1 D t fuel (AStar.init S)=some (true,st)) ∧
  (∀ fuel b st, AStar.check next h 1 D t fuel (AStar.init S)=some (b,st) →
    b=true ∧ Logs (P S r) (st.history.map AStar.Node.x) ∧
      Distinct (st.history.map AStar.Node.x))

theorem astar (opt : Exact (RealEdge n) S (rowGoal n) D) (cost : D=score n S+2*r) :
    AStarResult S D r := by
  have enum := standard_edges n
  have adm := admissible n
  obtain ⟨st,u,j,out,tr,least,goal⟩ :=
    AStar.reaches_goal enum adm (by decide) opt.1 .initRun (Nat.lt_succ_self _)
  exact ⟨⟨_,st,u,j,out,tr,least,goal⟩,
    fun _ _ _ p lo g => solve_logs enum (jump n) opt cost p lo g,
    fun _ _ p => cut_logs enum (jump n) cost p,
    check_logs enum (jump n) adm opt cost⟩

-- IDA* 的原程序以最小超限键作下一轮阈值。r 是失败轮数。
def IDAResult (S : Normal n) (D r : Nat) (prune : Bool) :=
  let next := adjacent n
  let h := score n
  let t := rowGoal n
  let E := RealEdge (T:=Number n) n
  (∀ fuel, fuel≤r → IDAStar.run next h 1 S t prune fuel=none) ∧
  (∃ a : IDAStar.Answer (Normal n), a.goal.x=t ∧ a.goal.g=D ∧ a.threshold=D ∧
    LastRound E next h S t prune r a.last ∧
    (∀ fuel, r<fuel → IDAStar.run next h 1 S t prune fuel=some a)) ∧
  (∀ i, i<r → ∀ T, h S+2*i≤T → T<h S+2*(i+1) →
    ∃ log, IDAStar.trial next h 1 S t prune T=.failed (some (h S+2*(i+1))) log ∧
      Logs (P S (i+1)) (log.map IDAStar.Frame.x)) ∧
  (0<r → ∃ a log, IDAStar.run next h 1 S t prune (D+1)=some a ∧
    a.last=some ⟨D-2,log⟩ ∧ a.goal.x=t ∧ a.goal.g=D ∧ a.threshold=D ∧
    IDAStar.trial next h 1 S t prune (D-2)=.failed (some D) log ∧
    Logs (P S r) (log.map IDAStar.Frame.x)) ∧
  (0<D → ∃ log, IDAStar.trial next h 1 S t prune (D-1)=.failed (some D) log ∧
    Logs (P S r) (log.map IDAStar.Frame.x))

theorem ida (opt : Exact (RealEdge n) S (rowGoal n) D) (cost : D=score n S+2*r)
    (prune : Bool) : IDAResult S D r prune := by
  have enum := standard_edges n
  have adm := admissible n
  obtain ⟨a,b⟩ := rounds_exact enum (jump n) adm opt cost prune
  exact ⟨a,b,fun _ lt _ le hi => all_rounds enum (jump n) adm opt cost lt le hi prune,
    fun pos => last_exact enum (jump n) adm opt cost pos prune,
    fun pos => ida_check enum (jump n) adm opt cost pos prune⟩

theorem count {l v : List (Normal n)} (a : Logs (P S r) l) (b : Logs (P S r) v) :
    cardinal l=cardinal v := by
  apply Nat.le_antisymm
  · apply length_le (dedup_distinct _)
    intro x hx
    exact (mem_dedup _ _).mpr ((b x).mpr ((a x).mp ((mem_dedup _ _).mp hx)))
  apply length_le (dedup_distinct _)
  intro x hx
  exact (mem_dedup _ _).mpr ((a x).mpr ((b x).mp ((mem_dedup _ _).mp hx)))

def Complete (S : Normal n) (D r : Nat) :=
  Exact (RealEdge n) S (rowGoal n) D ∧ D=score n S+2*r ∧
  AStarResult S D r ∧ (∀ prune, IDAResult S D r prune) ∧
  (∃ c, (∃ l, Logs (P S r) l) ∧ ∀ l, Logs (P S r) l → cardinal l=c)

theorem complete (opt : Exact (RealEdge n) S (rowGoal n) D) :
    ∃ r, Complete S D r := by
  obtain ⟨r,cost⟩ := gap opt.1
  have a := astar opt cost
  refine ⟨r,opt,cost,a,ida opt cost,?_⟩
  obtain ⟨fuel,st,out⟩ := a.2.2.2.1
  have logs := (a.2.2.2.2 _ _ _ out).2.1
  exact ⟨_,⟨_,logs⟩,fun l good => count good logs⟩

theorem all (solution : Walk (RealEdge n) S k (rowGoal n)) :
    let D := Relative.distance (RealEdge n) (rowGoal n) S
    ∃ r, Complete S D r :=
  complete (Relative.distance_exact solution)

end StandardMD
#print axioms StandardMD.all
#print axioms StandardMD.complete
#print axioms StandardMD.astar
#print axioms StandardMD.ida
