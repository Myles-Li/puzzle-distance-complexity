-- SPDX-License-Identifier: MIT
-- 将三点展开的编号分拆为普通点表和控制点表。每个控制点有独立的普通中点。
import LoopQDef
namespace LoopLock.Quant
open Network Sparse Family
open SAT (Truth Formula Raw Node Choice Three)
open SAT.Node Network.Pin
variable {q : Nat} (cs : Raw)

theorem in_pool {p : Pin Node} (h : p∈team cs q) : number cs q p ∈ pool cs q :=
  List.mem_map.mpr ⟨p,h,rfl⟩

theorem pool_distinct (q : Nat) : distinct (pool cs q) :=
  code_diff (team_ok cs q).diff (fun _ m => m)

theorem pin_live (i : Fin q) : O (K (key cs i)) ∈ team cs q :=
  ((team_ok cs q).mem _).mpr (Nat.le_of_lt (key_bound cs i))
theorem dest_live (i : Fin q) (b : Bool) : I (branch (key cs i) b) ∈ team cs q := by
  apply ((team_ok cs q).mem _).mpr
  cases b <;> exact key_bound cs i
theorem stem_live (i : Fin q) : M (K (key cs i)) ∈ team cs q :=
  ((team_ok cs q).mem _).mpr (Nat.le_of_lt (key_bound cs i))

theorem pin_inj (i j : Fin q) (h : pin cs i=pin cs j) : i=j :=
  key_inj cs (Node.K.inj (Pin.O.inj (code_inj (pin_live _ i) (pin_live _ j) h)))
theorem stem_inj (i j : Fin q) (h : stem cs i=stem cs j) : i=j :=
  key_inj cs (Node.K.inj (Pin.M.inj (code_inj (stem_live _ i) (stem_live _ j) h)))
theorem dest_inj (i j : Fin q) (a b : Bool) (h : dest cs i a=dest cs j b) :
    i=j ∧ a=b := by
  have e := Pin.I.inj (code_inj (dest_live cs i a) (dest_live cs j b) h)
  cases a <;> cases b <;> simp [branch] at e
  all_goals exact ⟨key_inj cs e,rfl⟩

theorem pin_mem (i : Fin q) : pin cs i ∈ marked cs q :=
  List.mem_map.mpr ⟨i,ids_all i,rfl⟩

theorem plain_eq (q : Nat) (u : Int) :
    u ∈ plain cs q ↔ u ∈ pool cs q ∧ u ∉ marked cs q := by simp only [plain,List.mem_filter,decide_eq_true_eq]

theorem ordinary {p : Pin Node} (h : p∈team cs q) (n : ∀ i : Fin q, p≠O (K (key cs i))) :
    number cs q p ∈ plain cs q := by
  refine (plain_eq _ _ _).mpr ⟨in_pool _ h,?_⟩
  intro t
  obtain ⟨i,_,z⟩ := List.mem_map.mp t
  exact n i (code_inj h (pin_live _ _) z.symm)

theorem target (i : Fin q) (b : Bool) : dest cs i b ∈ plain cs q :=
  ordinary cs (dest_live _ _ _) (by simp)
theorem stem_mem (i : Fin q) : stem cs i ∈ plain cs q :=
  ordinary cs (stem_live _ _) (by simp)
theorem pin_dest (i j : Fin q) (b : Bool) : pin cs i ≠ dest cs j b :=
  fun h => ((plain_eq _ _ _).mp (target _ _ _)).2 (h ▸ pin_mem cs i)

theorem keep_distinct (p : Int → Bool) {l : List Int} (d : distinct l) : distinct (l.filter p) := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    rw [List.filter_cons]
    split
    · exact ⟨fun m => d.1 (List.mem_filter.mp m).1,ih d.2⟩
    exact ih d.2

theorem of_uniq {l : List Int} (d : uniq l) : distinct l := by
  induction l with
  | nil => trivial
  | cons i l ih => exact ⟨d.1,ih d.2⟩

theorem whole_order (q : Nat) : Order (pool cs q) (net cs q).vs := by
  change Order (pool cs q) (plain cs q ++ marked cs q)
  refine ⟨distinct_cat.mpr ⟨keep_distinct _ (pool_distinct cs q),
    of_uniq (uniq_map _ (pin_inj cs) (ids_clean q)),fun _ m => ((plain_eq _ _ _).mp m).2⟩,?_⟩
  intro u
  rw [mem_cat,plain_eq]
  constructor
  · rintro (m|m)
    · exact m.1
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    exact in_pool cs (pin_live cs i)
  intro h
  by_cases t : u∈marked cs q
  · exact .inr t
  exact .inl ⟨h,t⟩

theorem keys_present (q : Nat) {v : Int} (m : v∈(net cs q).vs) :
    ∃ p, p∈team cs q ∧ number cs q p=v :=
  List.mem_map.mp (((whole_order cs q).members v).mp m)

theorem base_bound (q : Nat) : (net cs q).ids.length ≤ (net cs q).base.length := by
  have m := subset_size (ys:=plain cs q) (of_uniq (uniq_map _ (stem_inj cs) (ids_clean q)))
    (fun v h => by obtain ⟨i,_,rfl⟩ := List.mem_map.mp h; exact stem_mem cs i)
  rw [List.length_map] at m
  exact m

theorem bound (q : Nat) {cs : Raw} (h : Three cs) :
    (net cs q).vs.length ≤ 108*(cs.length+q)+45 := by
  rw [(whole_order cs q).len (pool_distinct _ _)]
  have a := m_bound (pad_three cs q h)
  rw [pad_length] at a
  exact a

end LoopLock.Quant
#print axioms LoopLock.Quant.whole_order
#print axioms LoopLock.Quant.bound
#print axioms LoopLock.Quant.base_bound

