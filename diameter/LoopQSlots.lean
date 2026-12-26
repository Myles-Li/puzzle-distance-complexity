-- SPDX-License-Identifier: MIT
-- 较细的精确规模：保护式两子句内分别只取一次的变量，且原第二、三文字同名时合并一次。
import LoopQNet
namespace LoopLock.Quant
open Network Sparse Family
open SAT (Truth Formula Raw Node Choice Three)
open SAT.Node Network.Pin
variable {q : Nat} (cs : Raw)

open SAT (Clause Port names numbered)
set_option maxHeartbeats 900000

def once : List Nat → List Nat
  | [] => []
  | j::js => if j∈js then once js else j::once js

theorem once_mem (x : Nat) (l : List Nat) : x∈once l ↔ x∈l := by
  induction l with
  | nil => exact Iff.rfl
  | cons i l ih =>
    rw [once,List.mem_cons]
    split
    · next m =>
      rw [ih]
      exact ⟨.inr,fun h => h.elim (fun e => e.symm ▸ m) id⟩
    rw [List.mem_cons,ih]

theorem once_diff (l : List Nat) : uniq (once l) := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    rw [once]
    split
    · exact ih
    next h => exact ⟨fun m => h ((once_mem _ _).mp m),ih⟩

def arity (ps : List Port) := (once (ps.map Prod.fst)).length

theorem fresh_port {p : Port} {ps : List Port} (fresh : ∀ t, t∈ps → t.1≠p.1) :
    arity (p::ps)=arity ps+1 := by
  unfold arity
  have h : p.1∉ps.map Prod.fst := by
    intro m
    obtain ⟨t,a,b⟩ := List.mem_map.mp m
    exact fresh t a b
  rw [List.map_cons,once,if_neg h,List.length_cons]

theorem column_uses (cs : Raw) (j : Nat) (i : Nat) :
    touches (protect cs) i j=true ↔ i∈(protectedC cs j).map Prod.fst := by
  simp only [touches,Bool.or_eq_true,protect,decide_eq_true_eq,List.mem_map]
  constructor
  · rintro (h|h)
    · exact ⟨_,h,rfl⟩
    exact ⟨_,h,rfl⟩
  rintro ⟨⟨p,v⟩,m,e⟩
  change p=i at e
  subst p
  cases v
  · exact .inr m
  exact .inl m

theorem column_count (cs : Raw) (j : Nat) :
    ((nums (protect cs).vars).filter (fun i => touches (protect cs) i j)).length =
      arity (protectedC cs j) := by
  unfold arity
  apply Nat.le_antisymm
  · apply uniq_size (uniq_filter (nums_uniq _) _)
    intro i m
    exact (once_mem _ _).mpr ((column_uses _ _ _).mp (List.mem_filter.mp m).2)
  apply uniq_size (once_diff _)
  intro i m
  have e := (once_mem _ _).mp m
  refine List.mem_filter.mpr ⟨nums_mem.mpr ?_,(column_uses _ _ _).mpr e⟩
  obtain ⟨p,a,rfl⟩ := List.mem_map.mp e
  exact protected_limited _ _ _ a

theorem slots_sum (cs : Raw) :
    slotsUsed (protect cs) (protect cs).vars =
      isum (fun j => (arity (protectedC cs j) : Int)) (nums (2*cs.length+1)) := by
  unfold slotsUsed span sites
  simp only [sum_filter]
  rw [isum_exchange]
  apply isum_ext
  intro j _
  rw [←sum_filter (nums (protect cs).vars) (fun i => touches (protect cs) i j),column_count]

theorem pair_reduce {j : Nat} (lt : j<cs.length) :
    arity (leftC cs j)+arity (rightC cs j)=
    3+arity (fstPort (numbered cs j))+arity (restPort (numbered cs j)) := by
  have u := (parts_limited cs j).1
  have v := (parts_limited cs j).2
  have a : ∀ t, t∈((aux cs j,true)::fstPort (numbered cs j)) → t.1≠(slack cs,true).1 := by
    intro t m
    rcases List.mem_cons.mp m with rfl|m
    · simp [slack,aux]; omega
    have b := u t m
    simp [slack]; omega
  have b : ∀ t, t∈fstPort (numbered cs j) → t.1≠(aux cs j,true).1 := by
    intro t m
    have d := u t m
    simp [aux]; omega
  have c : ∀ t, t∈restPort (numbered cs j) → t.1≠(aux cs j,false).1 := by
    intro t m
    have d := v t m
    simp [aux]; omega
  rw [leftC,rightC,fresh_port a,fresh_port b,fresh_port c]
  omega

def loss : Clause → Nat
  | [_,p,q] => if p.1=q.1 then 1 else 0
  | _ => 0

theorem loss_low (c : Clause) : 3*loss c≤c.length := by
  rw [loss]
  split
  · split <;> simp
  exact Nat.zero_le _

theorem tail_count {j : Nat} {c : Clause}
    (e : cs.get? j=some c) (w : c.length≤3) :
    arity (fstPort (numbered cs j))+arity (restPort (numbered cs j))+loss c=c.length := by
  rw [numbered,e]
  cases c with
  | nil => rfl
  | cons a c =>
    cases c with
    | nil => rfl
    | cons p c =>
      cases c with
      | nil => rfl
      | cons t c =>
        cases c with
        | cons r c => simp at w
        | nil =>
          have u := SAT.occurs (p:=p) (SAT.get_mem e) (by simp)
          have v := SAT.occurs (p:=t) (SAT.get_mem e) (by simp)
          have same : index p.1 (names cs)=index t.1 (names cs) ↔ p.1=t.1 :=
            ⟨fun h => code_inj u v (congrArg Int.ofNat h),fun h => by rw [h]⟩
          by_cases h : p.1=t.1
          · simp [arity,fstPort,restPort,once,SAT.number,loss,h]
          have d := mt same.mp h
          simp [arity,fstPort,restPort,once,SAT.number,loss,h,d]

end LoopLock.Quant
#print axioms LoopLock.Quant.slots_sum
#print axioms LoopLock.Quant.tail_count

