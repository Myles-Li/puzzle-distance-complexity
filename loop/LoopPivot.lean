-- 增加一个可配对的二点分量，比较左右两组的不可满足实例数。
import LoopReady
namespace LoopLock.Compare
open LoopLock.SumGraph

structure Profile (A : Batch) (a u : Nat) : Prop where
  valid : Valid A
  ready : Ready A a u
  cost : pc A.vs A.es=a+u
  rest : 2*a≤pc A.rest A.es
  count : A.ports.length=a

variable {A B : Batch} {a b u v : Nat}

theorem Profile.add (p : Profile A a u) (q : Profile B b v) :
    Profile (plus A B) (a+b) (u+v) := by
  refine ⟨p.valid.plusOk q.valid,p.ready.add q.ready,?_,?_,?_⟩
  · dsimp only [plus]
    rw [sum_pc p.valid.graph.points q.valid.graph.points,p.cost,q.cost]
    omega
  · dsimp only [plus]
    rw [sum_pc p.valid.restDiff q.valid.restDiff]
    have := p.rest
    have := q.rest
    omega
  · dsimp only [plus]
    rw [union_length,p.count,q.count]

def pivot : Batch := ⟨[0,1],[(0,1)],[0],[1]⟩

theorem pivotOk : Valid pivot := by
  refine ⟨⟨by decide,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · simp [pivot,distinct]
  · intro s h
    simp [pivot] at h
    subst s; simp [pivot]
  · simp [pivot,noRepeat,adjacent]
  · intro i h
    simp [pivot] at h
    rcases h with rfl|rfl <;> simp [pivot,degree,isum,bit]
  · simp [pivot,distinct]
  · simp [pivot,distinct]
  · simp [pivot]
  · intro i; simp [pivot]; omega

theorem pivotReady : Ready pivot 0 1 := by
  refine ⟨[[0,1]],[],order_self pivotOk.graph.points,?_,trivial,?_,rfl,rfl⟩
  · simp [pivot,allPaths,path,chain,adjacent]
  · intro p m
    simp at m
    exact ⟨0,[1],m,List.mem_cons_self _ _⟩

theorem pivotCost : pc pivot.vs pivot.es=1 := by
  apply (pc_hamilton pivotOk.graph.points (by decide)).mpr
  exact ⟨_,order_self pivotOk.graph.points,by simp [pivot,path,chain,adjacent]⟩

theorem pivotRest : pc pivot.rest pivot.es=1 := by
  apply (pc_hamilton pivotOk.restDiff (by decide)).mpr
  exact ⟨_,order_self pivotOk.restDiff,by simp [pivot,path,chain]⟩

def marker := tag false (tag false 0)
def neighbor := tag false (tag false 1)

def GoodFirst (vs : List Int) (es : List Slot) (x : Int) : Prop :=
  ∃ pi, Order vs (x::pi) ∧ pieces es (x::pi)=pc vs es

theorem pivot_value (p : Profile A a u) (q : Profile B b v) :
    pc (points (plus pivot A) B) (lines (plus pivot A) B)=a+b+max (u+1) v := by
  have left := pivotOk.plusOk p.valid
  have up := upper left q.valid (pivotReady.add p.ready) q.ready
  obtain ⟨pi,ord,cost⟩ := pc_order (joined_graph left q.valid).points (lines (plus pivot A) B)
  have h := left_cut left q.valid ord
  have k := right_cut left q.valid ord
  change pc (unionV pivot.rest A.rest) (unionE pivot.es A.es)+_≤_+(unionV pivot.ports A.ports).length at h
  change pc (unionV pivot.vs A.vs) (unionE pivot.es A.es)+_≤_+B.ports.length at k
  rw [sum_pc pivotOk.restDiff p.valid.restDiff,pivotRest,q.cost,union_length,p.count,cost] at h
  rw [sum_pc pivotOk.graph.points p.valid.graph.points,pivotCost,p.cost,q.count,cost] at k
  rw [show pivot.ports.length=1 from rfl] at h
  have := p.rest
  have := q.rest
  omega

theorem pivot_necessary (p : Profile A a u) (q : Profile B b v)
    (h : GoodFirst (points (plus pivot A) B) (lines (plus pivot A) B) marker) : v≤u := by
  obtain ⟨pi,ord,cost⟩ := h
  have e := endpoint_cut (pivotOk.plusOk p.valid) q.valid
    (show (plus pivot A).ports=tag false 0::A.ports.map (tag true) from rfl) ord
  change pc (unionV pivot.rest A.rest) (unionE pivot.es A.es)+_≤_+_ at e
  rw [sum_pc pivotOk.restDiff p.valid.restDiff,pivotRest,q.cost,List.length_map,p.count,
    ←show marker=tag false (tag false 0) from rfl,cost,pivot_value p q] at e
  have := p.rest
  omega

#print axioms pivot_value
#print axioms pivot_necessary
end LoopLock.Compare

namespace LoopLock.Compare
open LoopLock.SumGraph
variable {A B : Batch} {a b u v : Nat}

theorem pivot_points (A B : Batch) : points (plus pivot A) B =
    [marker,neighbor] ++ (A.vs.map (tag false ∘ tag true) ++ B.vs.map (tag true)) := by
  simp [points,plus,unionV,pivot,marker,neighbor,List.map_append,List.map_map]

theorem pivot_edge (x : Valid A) (y : Valid B) :
    adjacent (lines (plus pivot A) B) marker neighbor := by
  apply old_edge (pivotOk.plusOk x) y
  apply (left_adj _ _ _ _).mpr
  apply (left_adj _ _ _ _).mpr
  simp [adjacent,pivot]

theorem pivot_sufficient (p : Profile A a u) (q : Profile B b v) (h : v≤u) :
    GoodFirst (points (plus pivot A) B) (lines (plus pivot A) B) marker := by
  have x := pivotOk.plusOk p.valid
  have d := (joined_graph x q.valid).points
  rw [pivot_points] at d
  obtain ⟨pi,ord,cost⟩ := ready_join (es:=lines (plus pivot A) B) p.ready q.ready
    (f:=tag false ∘ tag true) (g:=tag true) (distinct_cat.mp d).2.1
    (fun i j t => old_edge x q.valid
      ((left_adj _ _ _ _).mpr ((right_adj _ _ i j).mpr t)))
    (fun i j t => old_edge x q.valid ((right_adj _ _ i j).mpr t))
    (fun i j t z => crosses (A:=plus pivot A) (member_right.mpr t) z)
  have z : Order (points (plus pivot A) B) (marker::neighbor::pi) := by
    rw [pivot_points]
    exact transfer (order_self (distinct_cat.mp d).1) ord d
  refine ⟨_,z, Nat.le_antisymm ?_ (pc_le (joined_graph x q.valid).points _ z)⟩
  rw [pieces_cons,pieces_cons,pivot_value p q]
  have zero : rise (lines (plus pivot A) B) marker (neighbor::pi)=0 := by
    change gap _ _ _=0
    unfold gap
    exact if_pos (pivot_edge p.valid q.valid)
  rw [zero]
  have := rise_le (lines (plus pivot A) B) neighbor pi
  omega

theorem comparator (p : Profile A a u) (q : Profile B b v) :
    GoodFirst (points (plus pivot A) B) (lines (plus pivot A) B) marker ↔ v≤u :=
  ⟨pivot_necessary p q,pivot_sufficient p q⟩

#print axioms comparator
end LoopLock.Compare
