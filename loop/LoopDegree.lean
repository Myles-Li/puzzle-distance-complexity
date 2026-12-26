-- 三文字子句放宽后最多四个文字。每个入端或出端再加一个中点，最大度至多 5。
import LoopClause
namespace LoopLock.SAT
open LoopLock Network Node Pin

theorem lit_ports {f : Formula} (sm : narrow f) {j : Nat} (hj : j≤f.clauses) :
    ∃ ps : List Port, ps.length≤4 ∧ ∀ i d, lit f i j d=true → (i,d) ∈ ps := by
  by_cases eq : j=f.clauses
  · subst j
    refine ⟨[(f.vars,false)],by simp,?_⟩
    intro i d h
    simpa [lit] using h
  · obtain ⟨ps,l,a⟩ := sm j (by omega)
    refine ⟨(f.vars,true)::ps,by rw [List.length_cons]; omega,?_⟩
    intro i d h
    rw [lit,if_neg eq] at h
    by_cases z : i=f.vars
    · rw [if_pos z] at h
      exact List.mem_cons.mpr (Or.inl (Prod.ext z h))
    · rw [if_neg z] at h
      exact List.mem_cons.mpr (Or.inr (a i d h))

def intoC (j : Nat) (p : Port) : Node :=
  if p.2 then A p.1 j else B p.1 j
def outC (j : Nat) (p : Port) : Node :=
  if p.2 then B p.1 j else A p.1 j

theorem clause_ports {f : Formula} {j : Nat} {ps : List Port}
    (all : ∀ i d, lit f i j d=true → (i,d) ∈ ps) (y : Node) :
    (arc f y (C j)=true → y ∈ ps.map (intoC j)) ∧
    (arc f (C j) y=true → y ∈ ps.map (outC j)) := by
  constructor
  · intro h
    cases y <;> simp [arc] at h
    · cases h.1; exact List.mem_map.mpr ⟨_,all _ _ h.2,rfl⟩
    · cases h.1; exact List.mem_map.mpr ⟨_,all _ _ h.2,rfl⟩
  · intro h
    cases y <;> simp [arc] at h
    · cases h.1; exact List.mem_map.mpr ⟨_,all _ _ h.2,rfl⟩
    · cases h.1; exact List.mem_map.mpr ⟨_,all _ _ h.2,rfl⟩

theorem port_lists {f : Formula} (sm : narrow f) (x : Node) (hx : live f x) :
    ∃ a b : List Node, a.length≤4 ∧ b.length≤4 ∧
      ∀ y, live f y → (arc f y x=true → y ∈ a) ∧ (arc f x y=true → y ∈ b) := by
  cases x with
  | C j =>
    obtain ⟨ps,l,c⟩ := lit_ports sm (j:=j) hx
    exact ⟨ps.map (intoC j),ps.map (outC j),by rw [List.length_map]; exact l,
      by rw [List.length_map]; exact l,fun y _ => clause_ports c y⟩
  | K i =>
    refine ⟨[L (i-1),U (i-1)],[L i,U i],by simp,by simp,?_⟩
    intro y _
    cases y <;> simp [arc] <;> omega
  | L i =>
    refine ⟨[K i,G i 0],[G i 0,K (i+1)],by simp,by simp,?_⟩
    intro y _
    cases y <;> simp [arc] <;> omega
  | U i =>
    refine ⟨[K i,G i (f.clauses+1)],[G i (f.clauses+1),K (i+1)],by simp,by simp,?_⟩
    intro y _
    cases y <;> simp [arc] <;> omega
  | G i j =>
    let t := [prior i j,later f i j]
    refine ⟨t,t,by simp [t],by simp [t],?_⟩
    intro y hy
    constructor
    · intro h; simpa [t] using guard_neighbor hy (Or.inr h)
    · intro h; simpa [t] using guard_neighbor hy (Or.inl h)
  | A i j =>
    let t := [G i j,B i j,C j]
    refine ⟨t,t,by simp [t],by simp [t],?_⟩
    intro y _
    constructor
    · intro h; simpa [t] using A_neighbor (Or.inr h)
    · intro h; simpa [t] using A_neighbor (Or.inl h)
  | B i j =>
    let t := [G i (j+1),A i j,C j]
    refine ⟨t,t,by simp [t],by simp [t],?_⟩
    intro y _
    constructor
    · intro h; simpa [t] using B_neighbor (Or.inr h)
    · intro h; simpa [t] using B_neighbor (Or.inl h)

#print axioms port_lists
end LoopLock.SAT

namespace LoopLock.SAT
open LoopLock Network Pin

theorem pin_ports {f : Formula} (sm : narrow f) (x : Pin Node) (hx : live f (owner x)) :
    ∃ ps : List (Pin Node), ps.length≤5 ∧
      ∀ y, live f (owner y) → wire (arc f) x y=true → y ∈ ps := by
  obtain ⟨a,b,sa,sb,h⟩ := port_lists sm _ hx
  cases x with
  | I v =>
    refine ⟨M v::a.map O,by rw [List.length_cons,List.length_map]; omega,?_⟩
    intro y hy e
    rcases wire_I e with z|⟨w,z,k⟩
    · exact List.mem_cons.mpr (Or.inl z)
    · subst y
      exact List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨w,(h w hy).1 k,rfl⟩))
  | O v =>
    refine ⟨M v::b.map I,by rw [List.length_cons,List.length_map]; omega,?_⟩
    intro y hy e
    rcases wire_O e with z|⟨w,z,k⟩
    · exact List.mem_cons.mpr (Or.inl z)
    · subst y
      exact List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨w,(h w hy).2 k,rfl⟩))
  | M v =>
    refine ⟨[I v,O v],by simp,?_⟩
    intro y _ e; simpa using wire_M e

theorem graph_five {f : Formula} (sm : narrow f) :
    Graph (vertices f) (links f) 5 := by
  have enum := (fallback_enum f).expandEnum
  apply graph_bound (edge:=wire (arc f)) enum.diff (by decide)
  intro x hx
  obtain ⟨ps,len,t⟩ := pin_ports sm x ((enum.mem x).mp hx)
  refine ⟨ps.map (code (expand (fallback f))),by rw [List.length_map]; exact len,?_⟩
  intro y hy e
  have h := t y ((enum.mem y).mp hy) (of_edge (wire_sym _) hx hy e)
  exact List.mem_map.mpr ⟨y,h,rfl⟩

#print axioms graph_five
end LoopLock.SAT
