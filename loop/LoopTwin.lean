-- 双侧各有一条额外二点路。指定两个开局，第一条可行当且仅当左侧未满足数严格更大。
import LoopBit
namespace LoopLock.Compare
open LoopLock.SumGraph
variable {A B : Batch} {a b u v : Nat}

def pairV (A B : Batch) := points (plus pivot A) (plus pivot B)
def pairE (A B : Batch) := lines (plus pivot A) (plus pivot B)
def other := tag true (tag false 0)
def second := tag true (tag false 1)

theorem pivot_cost (p : Profile A a u) :
    pc (plus pivot A).vs (plus pivot A).es=1+(a+u) := by
  dsimp only [plus]
  rw [sum_pc pivotOk.graph.points p.valid.graph.points,pivotCost,p.cost]

theorem pivot_rest (p : Profile A a u) : 1+2*a ≤ pc (plus pivot A).rest (plus pivot A).es := by
  dsimp only [plus]
  rw [sum_pc pivotOk.restDiff p.valid.restDiff,pivotRest]
  exact Nat.add_le_add_left p.rest _

theorem pivot_count (p : Profile A a u) : (plus pivot A).ports.length=1+a := by
  dsimp only [plus]
  rw [union_length,p.count]
  rfl

theorem twin_value (p : Profile A a u) (q : Profile B b v) :
    pc (pairV A B) (pairE A B)=a+b+1+max u v := by
  have x := pivotOk.plusOk p.valid
  have y := pivotOk.plusOk q.valid
  have up := upper x y (pivotReady.add p.ready) (pivotReady.add q.ready)
  obtain ⟨pi,ord,cost⟩ := pc_order (joined_graph x y).points (lines (plus pivot A) (plus pivot B))
  have l := left_cut x y ord
  have r := right_cut x y ord
  rw [pivot_cost q,pivot_count p,cost] at l
  rw [pivot_cost p,pivot_count q,cost] at r
  have := pivot_rest p
  have := pivot_rest q
  unfold pairV pairE
  omega

theorem left_need (p : Profile A a u) (q : Profile B b v)
    (h : GoodFirst (pairV A B) (pairE A B) marker) : v<u := by
  obtain ⟨pi,ord,cost⟩ := h
  have e := endpoint_cut (pivotOk.plusOk p.valid) (pivotOk.plusOk q.valid)
    (show (plus pivot A).ports=tag false 0::A.ports.map (tag true) from rfl) ord
  rw [pivot_cost q,List.length_map,p.count] at e
  have := pivot_rest p
  rw [twin_value p q] at cost
  unfold marker pairE at cost
  omega

theorem right_need (p : Profile A a u) (q : Profile B b v)
    (h : GoodFirst (pairV A B) (pairE A B) other) : u<v := by
  obtain ⟨pi,ord,cost⟩ := h
  have e := after_right (pivotOk.plusOk p.valid) (pivotOk.plusOk q.valid) ord
  have first : (plus pivot B).ports=tag false 0::B.ports.map (tag true) := rfl
  rw [first,List.map_cons,other] at e
  have z := Nat.le_trans e (remove_first _ _ _ _)
  rw [pivot_cost p,List.length_map,List.length_map,q.count] at z
  have := pivot_rest q
  rw [twin_value p q] at cost
  unfold other pairE at cost
  omega

theorem prepend_pair {vs pi : List Int} {es : List Slot} {x y : Int} {zs : List Int}
    (d : distinct vs) (ord : Order vs ([x,y]++zs))
    (r : Order zs pi) (hit : adjacent es x y) (cost : pieces es pi+1≤pc vs es) :
    GoodFirst vs es x := by
  have z := order_comp ord (transfer (order_self (distinct_cat.mp ord.diff).1) r ord.diff)
  refine ⟨y::pi,z,Nat.le_antisymm ?_ (pc_le d _ z)⟩
  rw [pieces_cons,pieces_cons]
  have zero : rise es x (y::pi)=0 := by
    change gap _ _ _=0
    unfold gap
    exact if_pos hit
  rw [zero]
  have := rise_le es y pi
  omega

theorem left_have (p : Profile A a u) (q : Profile B b v) (lt : v<u) :
    GoodFirst (pairV A B) (pairE A B) marker := by
  have x := pivotOk.plusOk p.valid
  have y := pivotOk.plusOk q.valid
  have d := (joined_graph x y).points
  have e := pivot_points A (plus pivot B)
  have ord := order_self d
  conv at ord => rhs; rw [e]
  obtain ⟨pi,r,cost⟩ := ready_join (es:=pairE A B) p.ready (pivotReady.add q.ready)
    (f:=tag false ∘ tag true) (g:=tag true) (distinct_cat.mp ord.diff).2.1
    (fun i j t => old_edge x y ((left_adj _ _ _ _).mpr ((right_adj _ _ i j).mpr t)))
    (fun i j t => old_edge x y ((right_adj _ _ i j).mpr t))
    (fun i j t z => crosses (A:=plus pivot A) (B:=plus pivot B) (member_right.mpr t) z)
  apply prepend_pair d ord r (pivot_edge p.valid y)
  change pieces (pairE A B) pi+1≤pc (pairV A B) (pairE A B)
  rw [twin_value p q]
  omega

#print axioms twin_value
#print axioms left_need
#print axioms right_need
#print axioms left_have
end LoopLock.Compare

namespace LoopLock.Compare
open LoopLock.SumGraph
variable {A B : Batch} {a b u v : Nat}

theorem bring_front {xs ys zs : List Int} (d : distinct (xs++(ys++zs))) :
    Order (xs++(ys++zs)) (ys++(xs++zs)) := by
  have k := exchange d
  rw [List.append_assoc] at k
  have t := distinct_cat.mp k.diff
  exact order_comp k (transfer (order_self t.1) (exchange t.2.1) k.diff)

theorem right_order (x : Valid A) (y : Valid B) :
    Order (pairV A B) ([other,second] ++
      ((plus pivot A).vs.map (tag false) ++ B.vs.map (tag true ∘ tag true))) := by
  have d : distinct (pairV A B) := (joined_graph (pivotOk.plusOk x) (pivotOk.plusOk y)).points
  have e : pairV A B=(plus pivot A).vs.map (tag false) ++
      ([other,second]++ B.vs.map (tag true ∘ tag true)) := by
    simp [pairV,points,plus,unionV,pivot,other,second,List.map_append,List.map_map]
  rw [e] at d ⊢
  exact bring_front d

theorem right_edge (x : Valid A) (y : Valid B) : adjacent (pairE A B) other second := by
  apply old_edge (pivotOk.plusOk x) (pivotOk.plusOk y)
  apply (right_adj _ _ _ _).mpr
  apply (left_adj _ _ _ _).mpr
  simp [adjacent,pivot]

theorem right_have (p : Profile A a u) (q : Profile B b v) (lt : u<v) :
    GoodFirst (pairV A B) (pairE A B) other := by
  have x := pivotOk.plusOk p.valid
  have y := pivotOk.plusOk q.valid
  have ord := right_order p.valid q.valid
  obtain ⟨pi,r,cost⟩ := ready_join (es:=pairE A B) (pivotReady.add p.ready) q.ready
    (f:=tag false) (g:=tag true ∘ tag true) (distinct_cat.mp ord.diff).2.1
    (fun i j t => old_edge x y ((left_adj _ _ i j).mpr t))
    (fun i j t => old_edge x y ((right_adj _ _ _ _).mpr ((right_adj _ _ i j).mpr t)))
    (fun i j t z => crosses (A:=plus pivot A) (B:=plus pivot B) t (member_right.mpr z))
  apply prepend_pair (joined_graph x y).points ord r (right_edge p.valid q.valid)
  change pieces (pairE A B) pi+1≤pc (pairV A B) (pairE A B)
  rw [twin_value p q]
  omega

theorem twin_ports (p : Profile A a u) (q : Profile B b v) :
    (GoodFirst (pairV A B) (pairE A B) marker ↔ v<u) ∧
    (GoodFirst (pairV A B) (pairE A B) other ↔ u<v) :=
  ⟨⟨left_need p q,left_have p q⟩,⟨right_need p q,right_have p q⟩⟩

#print axioms twin_ports
end LoopLock.Compare
