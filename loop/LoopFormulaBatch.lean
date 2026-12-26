-- 每个公式的分量达到比较器所需的精确代价、可拼接备用路与删点下界。
import LoopResidual
namespace LoopLock.Compare
open LoopLock.Network LoopLock.Network.Pin LoopLock.Sparse LoopLock.SumGraph
open LoopLock.SAT (Node Raw Three RawSat)
open LoopLock.SAT.Node

theorem main_path (cs : Raw) : path (graphE cs) (mainPath cs) := by
  have sub : ∀ i, i ∈ ordered (protect cs) (defaultX cs) (defaultW cs) → i ∈ sequence cs :=
    fun _ m => mem_cat.mpr (Or.inl m)
  exact (through_track (default_almost cs).good (Nat.le_refl _)).path sub

theorem spare_path (cs : Raw) : path (graphE cs) [cOut cs,cMid cs,cIn cs] := by
  have t : finalClause cs ∈ sequence cs := mem_cat.mpr (Or.inr (List.mem_cons_self _ _))
  exact ⟨Or.symm (right_edge t _),Or.symm (left_edge t _),trivial⟩

theorem spare_ready {cs : Raw} (h : Three cs) : Ready (single cs) 1 1 := by
  let tri := [cIn cs,cMid cs,cOut cs]
  have d := (graph_ok h).points
  rw [full_seq] at d
  have flipped := transfer (order_self (distinct_cat.mp d).1)
    (reverse_order (distinct_cat.mp d).2.1) d
  have ord := order_comp flipped (exchange flipped.diff)
  refine ⟨[tri.reverse],[mainPath cs],?_,
    ⟨spare_path cs,trivial⟩,⟨main_path cs,trivial⟩,?_,rfl,rfl⟩
  · dsimp only [single]
    rw [full_seq]
    simp only [concatenate,List.append_nil]
    exact ord
  · intro p m
    simp at m
    subst p
    exact ⟨_,_,rfl,List.mem_cons_self _ _⟩

theorem sat_ready {cs : Raw} (h : RawSat cs) : Ready (single cs) 1 0 := by
  obtain ⟨pi,ord,path⟩ := sat_complete h
  refine ⟨[],[pi],?_,trivial,⟨path,trivial⟩,?_,rfl,rfl⟩
  · simpa only [concatenate,List.nil_append,List.append_nil] using ord
  · simp [Hosted]

open Classical in
noncomputable def bad (cs : Raw) : Nat := if RawSat cs then 0 else 1

theorem single_profile {cs : Raw} (h : Three cs) : Profile (single cs) 1 (bad cs) := by
  refine ⟨single_ok h,?_,?_,?_,rfl⟩
  · unfold bad
    split
    · exact sat_ready (by assumption)
    · exact spare_ready h
  · dsimp only [single]
    unfold bad
    split
    · exact (pc_iff h).mpr (by assumption)
    · exact (pc_unsat h).mpr (by assumption)
  · dsimp only [single]
    exact two_rest h

def empty : Batch := ⟨[],[],[],[]⟩

theorem empty_profile : Profile empty 0 0 := by
  have d : distinct [] := trivial
  have ok : Valid empty := by
    refine ⟨⟨by decide,d,?_,trivial,?_⟩,d,d,?_,?_⟩ <;> simp [empty]
  refine ⟨ok,?_,?_,Nat.zero_le _,rfl⟩
  · exact ⟨[],[],order_self d,trivial,trivial,by simp [Hosted],rfl,rfl⟩
  · exact Nat.eq_zero_of_le_zero (pc_le d [] (order_self d))

def stack : List Raw → Batch
  | [] => empty
  | cs::xs => plus (single cs) (stack xs)

def Proper (xs : List Raw) : Prop := ∀ cs, cs ∈ xs → Three cs

noncomputable def uCount : List Raw → Nat
  | [] => 0
  | cs::xs => bad cs + uCount xs

def size : List Raw → Nat
  | [] => 0
  | cs::xs => (cs.length+1) + size xs

theorem profile {xs : List Raw} (h : Proper xs) :
    Profile (stack xs) xs.length (uCount xs) := by
  induction xs with
  | nil => exact empty_profile
  | cons cs xs ih =>
    rw [stack,uCount,List.length_cons,Nat.succ_eq_add_one,Nat.add_comm xs.length]
    exact (single_profile (h _ (List.mem_cons_self _ _))).add
      (ih (fun f m => h f (List.mem_cons.mpr (Or.inr m))))

theorem stack_size {xs : List Raw} (h : Proper xs) : (stack xs).vs.length ≤ 108*size xs := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons cs xs ih =>
    have t := m_bound (h cs (List.mem_cons_self _ _))
    have e := ih (fun f m => h f (List.mem_cons.mpr (Or.inr m)))
    change (unionV (labelsV cs) (stack xs).vs).length≤_
    unfold mSize at t
    rw [union_length,size]
    omega

theorem count_bound (xs : List Raw) : uCount xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons cs xs ih =>
    rw [uCount,List.length_cons,bad]
    split <;> omega

#print axioms single_profile
#print axioms profile
#print axioms stack_size
end LoopLock.Compare
