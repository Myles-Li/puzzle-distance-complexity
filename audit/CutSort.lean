-- SPDX-License-Identifier: MIT
-- 按最高位秩建立输入的置换。排序后，非零变量形成前缀。
import CutOrder
set_option maxHeartbeats 1500000
namespace LiteralLength
variable {F : Field} {m n t r s i j : Nat} {f : Nat → Nat}

structure IndexOrder (F : Field) (s m : Nat) (f : Nat → Nat) : Prop where
  valid : ∀ i, i<m → f i<m
  atRank : ∀ i, i<m → rank m (key F s) (f i)=i

theorem sorting (F : Field) (s m : Nat) : ∃ f, IndexOrder F s m f := by
  have e (i : Nat) : ∃ j, i<m → j<m ∧ rank m (key F s) j=i := by
    by_cases h : i<m
    · obtain ⟨j,b,g⟩ := onto (rank_inj (key_inj F s m)) (fun _ => rank_range _) h
      exact ⟨j,fun _ => ⟨b,g⟩⟩
    exact ⟨0,fun q => False.elim (h q)⟩
  let f := fun i => Classical.choose (e i)
  exact ⟨f,fun i h => (Classical.choose_spec (e i) h).1,
    fun i h => (Classical.choose_spec (e i) h).2⟩

theorem IndexOrder.inj (h : IndexOrder F s m f) : Injective m f := by
  intro i j hi hj eq
  exact ((h.atRank i hi).symm.trans (congrArg (rank m (key F s)) eq)).trans (h.atRank j hj)

theorem IndexOrder.seen (h : IndexOrder F s m f) (hi : i<m) :
    i<activeCount F s m ↔ 0<leading F (f i) s := by
  have p := active_iff (F:=F) (s:=s) (h.valid i hi)
  rwa [h.atRank i hi] at p

theorem IndexOrder.sorted (h : IndexOrder F s m f) :
    Ordered (pull m f F) s (activeCount F s m) := by
  have b := active_bound F s m
  constructor
  · intro i hi
    have e : i<m := by omega
    rw [leading_pull h.inj e]
    exact (h.seen e).mp hi
  intro i j lt hj
  have ei : i<m := by omega
  have ej : j<m := by omega
  rw [leading_pull h.inj ei,leading_pull h.inj ej]
  have wi := (h.seen ei).mp (by omega)
  have wj := (h.seen ej).mp hj
  have ij : f i≠f j := by intro q;have := h.inj _ _ ei ej q;omega
  have neq := lead_diff ij wi
  by_cases ok : leading F (f i) s<leading F (f j) s
  · exact ok
  have rev : key F s (f j)<key F s (f i) := by
    rw [key,if_neg (by omega),key,if_neg (by omega)]
    omega
  have r := rank_lt (h.valid j ej) rev
  rw [h.atRank i ei,h.atRank j ej] at r
  omega

theorem IndexOrder.silent (h : IndexOrder F s m f) (lo : activeCount F s m≤i)
    (hi : i<m) : read (pull m f F) s i=0 := by
  have a := h.seen hi
  rw [read,coeff_pull h.inj hi]
  exact leading_zero (by omega)

variable {w : List Nat}

theorem rename_dist (inj : Injective m f) (ok : dist w)
    (range : ∀ i, i∈w → i<m) : dist (w.map f) := by
  induction w with
  | nil => trivial
  | cons i w ih =>
    rw [List.map_cons,dist]
    constructor
    · intro h
      obtain ⟨j,hj,eq⟩ := List.mem_map.mp h
      have same := inj j i (range j (List.mem_cons_of_mem _ hj)) (range i (List.mem_cons_self _ _)) eq
      exact ok.1 (same ▸ hj)
    exact ih ok.2 (fun j h => range _ (List.mem_cons_of_mem _ h))

theorem rename_group (inj : Injective m f) (valid : ∀ i, i<m → f i<m)
    (h : Group 0 m t w) : Group 0 m t (w.map f) := by
  refine ⟨by rw [List.length_map,h.1],rename_dist inj h.2.1 (fun i q => (h.2.2 i q).2),?_⟩
  intro i hi
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hi
  exact ⟨Nat.zero_le _,valid _ (h.2.2 _ hz).2⟩

theorem value_map (F : Field) (s : Nat) (inj : Injective m f)
    (ok : ∀ i, i∈w → i<m) : value (pull m f F) s w=value F s (w.map f) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.map_cons,value,value,read,read,coeff_pull inj (ok _ (List.mem_cons_self _ _)),
      ih (fun j h => ok _ (List.mem_cons_of_mem _ h))]
end LiteralLength
#print axioms LiteralLength.sorting
#print axioms LiteralLength.IndexOrder.sorted
#print axioms LiteralLength.value_map
