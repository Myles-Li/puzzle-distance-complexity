-- 三文字公式稀疏链的最大度证明。
import LoopSparseCount
import LoopSparseSound
namespace LoopLock.Sparse
open LoopLock.SAT (Formula Node Truth Choice Sat narrow)
open LoopLock.Network LoopLock.SAT.Node
open LoopLock.SAT (Port)
open LoopLock.Network.Pin

def intoC (f : Formula) (j : Nat) (p : Port) : Node :=
  let k := index j (sites f p.1)
  if p.2 then A p.1 k else B p.1 k
def outC (f : Formula) (j : Nat) (p : Port) : Node :=
  let k := index j (sites f p.1)
  if p.2 then B p.1 k else A p.1 k

theorem clause_ports {f : Formula} {j : Nat} {ps : List Port}
    (all : ∀ i d, f.has i j d=true → (i,d) ∈ ps) (y : Node) (hy : live f y) :
    (arc f y (C j)=true → y ∈ ps.map (intoC f j)) ∧
    (arc f (C j) y=true → y ∈ ps.map (outC f j)) := by
  constructor
  · intro h
    cases y <;> simp [arc] at h
    · cases h.1
      exact List.mem_map.mpr ⟨_,all _ _ h.2,by simp [intoC,outC,(at_site hy.2).2]⟩
    · cases h.1
      exact List.mem_map.mpr ⟨_,all _ _ h.2,by simp [intoC,outC,(at_site hy.2).2]⟩
  · intro h
    cases y <;> simp [arc] at h
    · cases h.1
      exact List.mem_map.mpr ⟨_,all _ _ h.2,by simp [intoC,outC,(at_site hy.2).2]⟩
    · cases h.1
      exact List.mem_map.mpr ⟨_,all _ _ h.2,by simp [intoC,outC,(at_site hy.2).2]⟩

theorem port_lists {f : Formula} (sm : narrow f) (x : Node) (hx : live f x) :
    ∃ a b : List Node, a.length≤3 ∧ b.length≤3 ∧
      ∀ y, live f y → (arc f y x=true → y ∈ a) ∧ (arc f x y=true → y ∈ b) := by
  cases x with
  | C j =>
    obtain ⟨ps,l,c⟩ := sm j hx
    exact ⟨ps.map (intoC f j),ps.map (outC f j),by rw [List.length_map]; exact l,
      by rw [List.length_map]; exact l,fun y => clause_ports c y⟩
  | K i =>
    refine ⟨[L (i-1),U (i-1)],[L i,U i],by simp,by simp,?_⟩
    intro y _
    cases y <;> simp [arc] <;> omega
  | L i =>
    refine ⟨[K i,G i 0],[G i 0,K (i+1)],by simp,by simp,?_⟩
    intro y _
    cases y <;> simp [arc] <;> omega
  | U i =>
    refine ⟨[K i,G i (span f i)],[G i (span f i),K (i+1)],by simp,by simp,?_⟩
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
    let t := [G i j,B i j,C (site f i j)]
    refine ⟨t,t,by simp [t],by simp [t],?_⟩
    intro y _
    constructor
    · intro h; simpa [t] using A_neighbor (Or.inr h)
    · intro h; simpa [t] using A_neighbor (Or.inl h)
  | B i j =>
    let t := [G i (j+1),A i j,C (site f i j)]
    refine ⟨t,t,by simp [t],by simp [t],?_⟩
    intro y _
    constructor
    · intro h; simpa [t] using B_neighbor (Or.inr h)
    · intro h; simpa [t] using B_neighbor (Or.inl h)

#print axioms port_lists


theorem pin_ports {f : Formula} (sm : narrow f) (x : Pin Node) (hx : live f (owner x)) :
    ∃ ps : List (Pin Node), ps.length≤4 ∧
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

theorem graph_four {f : Formula} {xs : List Node} (enum : Enumeration (live f) xs)
    (sm : narrow f) : Graph (nodes (expand xs)) (compiled xs (arc f)) 4 := by
  have h := enum.expandEnum
  apply graph_bound (edge:=wire (arc f)) h.diff (by decide)
  intro x hx
  obtain ⟨ps,len,t⟩ := pin_ports sm x ((h.mem x).mp hx)
  refine ⟨ps.map (code (expand xs)),by rw [List.length_map]; exact len,?_⟩
  intro y hy e
  have a := t y ((h.mem y).mp hy) (of_edge (wire_sym _) hx hy e)
  exact List.mem_map.mpr ⟨y,a,rfl⟩

#print axioms graph_four
end LoopLock.Sparse
