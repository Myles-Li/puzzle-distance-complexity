-- 汇聚许多公式分量，并记下每个分量的一个连接点及删除后的顶点表。
import LoopDrop
import LoopNetwork
namespace LoopLock.Compare
open LoopLock.SumGraph LoopLock.Network

structure Batch where
  vs : List Int
  es : List Slot
  ports : List Int
  rest : List Int

structure Valid (A : Batch) : Prop where
  graph : Graph A.vs A.es 4
  portDiff : distinct A.ports
  restDiff : distinct A.rest
  sub : ∀ i, i ∈ A.ports → i ∈ A.vs
  mem : ∀ i, i ∈ A.rest ↔ i ∈ A.vs ∧ i ∉ A.ports

def plus (A B : Batch) : Batch :=
  ⟨unionV A.vs B.vs,unionE A.es B.es,unionV A.ports B.ports,unionV A.rest B.rest⟩

theorem Valid.plusOk {A B : Batch} (a : Valid A) (b : Valid B) : Valid (plus A B) := by
  refine ⟨union_graph a.graph b.graph,union_distinct a.portDiff b.portDiff,
    union_distinct a.restDiff b.restDiff,?_,?_⟩
  · intro i
    dsimp only [plus]
    rw [←color_tag i]
    cases color i with
    | false => rw [member_left,member_left]; exact a.sub _
    | true => rw [member_right,member_right]; exact b.sub _
  · intro i
    dsimp only [plus]
    rw [←color_tag i]
    cases color i with
    | false => rw [member_left,member_left,member_left]; exact a.mem _
    | true => rw [member_right,member_right,member_right]; exact b.mem _

def across (bs : List Int) : List Int → List Slot
  | [] => []
  | a::as => (bs.map (fun b => (a,b))) ++ across bs as

theorem across_mem {as bs : List Int} {s : Slot} :
    s ∈ across bs as ↔ s.1 ∈ as ∧ s.2 ∈ bs := by
  induction as with
  | nil => simp [across]
  | cons a as ih =>
    obtain ⟨x,y⟩ := s
    rw [across,mem_cat,List.mem_map,ih]
    simp [or_and_right,eq_comm]
    exact or_congr and_comm Iff.rfl

def connectors (A B : Batch) : List Slot :=
  across (B.ports.map (tag true)) (A.ports.map (tag false))

def points (A B : Batch) := unionV A.vs B.vs
def lines (A B : Batch) := prune (unionE A.es B.es ++ connectors A B)
def limit (A B : Batch) := (points A B).length+2

variable {A B : Batch}

theorem base_sub {s : Slot} (h : s ∈ unionE A.es B.es) (ne : s.1≠s.2) :
    adjacent (lines A B) s.1 s.2 :=
  prune_keep (mem_cat.mpr (Or.inl h)) ne

theorem base_edge {i j : Int} (h : adjacent (unionE A.es B.es) i j) (ne : i≠j) :
    adjacent (lines A B) i j :=
  h.elim (fun m => base_sub (A:=A) (B:=B) m ne)
    (fun m => Or.symm (base_sub (A:=A) (B:=B) m (Ne.symm ne)))

theorem crosses {u v : Int} (hu : u ∈ A.ports) (hv : v ∈ B.ports) :
    adjacent (lines A B) (tag false u) (tag true v) := by
  apply prune_keep
  · apply mem_cat.mpr; right
    exact across_mem.mpr ⟨List.mem_map.mpr ⟨_,hu,rfl⟩,List.mem_map.mpr ⟨_,hv,rfl⟩⟩
  · intro e; cases (tag_inj e).1

theorem actual_ends (a : Valid A) (b : Valid B) {s : Slot} (h : s ∈ lines A B) :
    s.1 ∈ points A B ∧ s.2 ∈ points A B ∧ s.1 ≠ s.2 := by
  obtain ⟨m,ne⟩ := prune_sub h
  rcases mem_cat.mp m with base|extra
  · exact (union_graph a.graph b.graph).endpoints _ base
  · obtain ⟨l,r⟩ := across_mem.mp extra
    obtain ⟨u,hu,e⟩ := List.mem_map.mp l
    obtain ⟨v,hv,f⟩ := List.mem_map.mp r
    exact ⟨e ▸ (member_left (ws:=B.vs)).mpr (a.sub _ hu),
      f ▸ (member_right (vs:=A.vs)).mpr (b.sub _ hv),ne⟩

theorem joined_graph (a : Valid A) (b : Valid B) :
    Graph (points A B) (lines A B) (limit A B) := by
  refine ⟨by unfold limit; omega,union_distinct a.graph.points b.graph.points,
    fun _ => actual_ends a b,prune_simple _,?_⟩
  intro x _
  have d : distinct (incident x (lines A B)) := incident_diff x (prune_simple _)
  have sub : ∀ i, i ∈ incident x (lines A B) → i ∈ points A B := by
    intro i m
    exact ((incident_iff _ _ _).mp m).elim
      (fun h => (actual_ends a b h).2.1) (fun h => (actual_ends a b h).1)
  have t := subset_size d sub
  rw [incident_size,limit]; omega

theorem reserve_port (a : Valid A) (b : Valid B) {x : Int} :
    degree (lines A B) x < (limit A B : Int) := by
  have d : distinct (incident x (lines A B)) := incident_diff x (prune_simple _)
  have sub : ∀ i, i ∈ incident x (lines A B) → i ∈ points A B := by
    intro i m
    exact ((incident_iff _ _ _).mp m).elim
      (fun h => (actual_ends a b h).2.1) (fun h => (actual_ends a b h).1)
  have t := subset_size d sub
  rw [incident_size,limit]; omega

#print axioms joined_graph
end LoopLock.Compare

namespace LoopLock.Compare
open LoopLock.SumGraph LoopLock.Network
variable {A B : Batch}

theorem old_edge {i j : Int} (a : Valid A) (b : Valid B)
    (h : adjacent (unionE A.es B.es) i j) : adjacent (lines A B) i j := by
  apply base_edge h
  have g := union_graph a.graph b.graph
  exact h.elim (fun t => (g.endpoints _ t).2.2) (fun t => Ne.symm (g.endpoints _ t).2.2)

theorem no_connectors {pi : List Int} (a : Valid A) (b : Valid B)
    (h : ∀ i j, i ∈ pi → j ∈ pi → (i,j) ∉ connectors A B) :
    pieces (lines A B) pi=pieces (unionE A.es B.es) pi := by
  apply pieces_eq
  intro i j hi hj
  constructor
  · intro e
    rcases e with t|t
    · exact Or.inl ((mem_cat.mp (prune_sub t).1).resolve_right (h i j hi hj))
    · exact Or.inr ((mem_cat.mp (prune_sub t).1).resolve_right (h j i hj hi))
  · exact old_edge a b

theorem left_rest (a : Valid A) (B : Batch) (i : Int) :
    i ∈ unionV A.rest B.vs ↔ i ∈ points A B ∧ i ∉ A.ports.map (tag false) := by
  rw [points,←color_tag i]
  cases color i with
  | false => rw [member_left,member_left,tag_member]; simp [a.mem]
  | true => rw [member_right,member_right,tag_member]; simp

theorem right_rest (A : Batch) (b : Valid B) (i : Int) :
    i ∈ unionV A.vs B.rest ↔ i ∈ points A B ∧ i ∉ B.ports.map (tag true) := by
  rw [points,←color_tag i]
  cases color i with
  | false => rw [member_left,member_left,tag_member]; simp
  | true => rw [member_right,member_right,tag_member]; simp [b.mem]

theorem after_left (a : Valid A) (b : Valid B) {pi : List Int}
    (ord : Order (points A B) pi) :
    pc A.rest A.es+pc B.vs B.es ≤ pieces (lines A B) (removeAll (A.ports.map (tag false)) pi) := by
  have o := drop_order ord (left_rest a B)
  have lo := pc_le (union_distinct a.restDiff b.graph.points) (unionE A.es B.es) o
  rw [sum_pc a.restDiff b.graph.points] at lo
  rw [no_connectors a b]
  · exact lo
  · intro i j hi _ m
    exact ((remove_mem ord.diff i).mp hi).2 (across_mem.mp m).1

theorem after_right (a : Valid A) (b : Valid B) {pi : List Int}
    (ord : Order (points A B) pi) :
    pc A.vs A.es+pc B.rest B.es ≤ pieces (lines A B) (removeAll (B.ports.map (tag true)) pi) := by
  have o := drop_order ord (right_rest A b)
  have lo := pc_le (union_distinct a.graph.points b.restDiff) (unionE A.es B.es) o
  rw [sum_pc a.graph.points b.restDiff] at lo
  rw [no_connectors a b]
  · exact lo
  · intro i j _ hj m
    exact ((remove_mem ord.diff j).mp hj).2 (across_mem.mp m).2

theorem left_cut (a : Valid A) (b : Valid B) {pi : List Int} (ord : Order (points A B) pi) :
    pc A.rest A.es+pc B.vs B.es ≤ pieces (lines A B) pi+A.ports.length := by
  have z := Nat.le_trans (after_left a b ord) (remove_bound _ _ _)
  rw [List.length_map] at z
  exact z

theorem right_cut (a : Valid A) (b : Valid B) {pi : List Int} (ord : Order (points A B) pi) :
    pc A.vs A.es+pc B.rest B.es ≤ pieces (lines A B) pi+B.ports.length := by
  have z := Nat.le_trans (after_right a b ord) (remove_bound _ _ _)
  rw [List.length_map] at z
  exact z

theorem endpoint_cut (a : Valid A) (b : Valid B) {x : Int} {us pi : List Int}
    (first : A.ports=x::us) (ord : Order (points A B) (tag false x::pi)) :
    pc A.rest A.es+pc B.vs B.es ≤ pieces (lines A B) (tag false x::pi)+us.length := by
  have z := after_left a b ord
  rw [first,List.map_cons] at z
  have t := Nat.le_trans z (remove_first _ _ _ _)
  rw [List.length_map] at t
  exact t

#print axioms left_cut
#print axioms endpoint_cut
end LoopLock.Compare
