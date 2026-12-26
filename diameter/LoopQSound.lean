-- SPDX-License-Identifier: MIT
-- 在控制位置，连接点唯一后继与首个守卫的通过方向一致，任意 Hamilton 路都读回指定赋值。
import LoopQForward
namespace LoopLock.Quant
open Network Sparse
open SAT (Truth Formula Raw Node Choice)
open SAT.Node Network.Pin
variable {q : Nat} (cs : Raw) (b : Fin q → Bool) {R : Node → Node → Prop}

abbrev Chosen (cs : Raw) (b : Fin q → Bool) (R : Node → Node → Prop) :=
  Flow (live (form cs q)) (cut cs true b) (K 0) (lastK (form cs q)) R

theorem forget (t : Chosen cs b R) : Use (form cs q) R := by
  exact ⟨fun e => ⟨(t.edge e).1,(t.edge e).2.1,cut_sub cs (t.edge e).2.2⟩,
    t.enter,t.leave,t.enters,t.leaves,t.noBack⟩

theorem follows (t : Chosen cs b R) (i : Fin q) :
    R (K (key cs i)) (branch (key cs i) (b i)) := by
  have m := key_bound cs i
  obtain ⟨v,d⟩ := t.leave (x:=K (key cs i)) (Nat.le_of_lt m) (by simp [lastK]; omega)
  have e := (t.edge d).2.2
  simp [cut,permit,owner_key] at e
  exact e.2 ▸ d

theorem forced (t : Chosen cs b R) (i : Fin q) :
    R (L (key cs i)) (G (key cs i) 0) ↔ b i=true := by
  let j := key cs i
  have m : j<(form cs q).vars := key_bound cs i
  have h := forget cs b t
  have z := follows cs b t i
  constructor
  · intro e
    obtain ⟨p,d⟩ := h.enter (x:=L j) m (by simp)
    have a := (h.edge d).2.2
    have inK : R (K j) (L j) := by
      cases p <;> simp [arc] at a
      · rw [a] at d; exact d
      rw [show _=j from a.1.symm,a.2] at d
      exact False.elim (h.noBack d e)
    have r := h.leaves inK z
    cases u : b i
    · simp [u,branch] at r
    rfl
  intro r
  rw [r] at z
  rcases guard_direction h m (Nat.zero_le _) with d|d
  · exact d.1
  have a := h.enters z d.2
  cases a

open Classical in
theorem decoded (t : Chosen cs b R) : Accept cs b := by
  apply (protected_accept cs b).mp
  have h := forget cs b t
  let truth := fun i => decide (R (L i) (G i 0))
  refine ⟨truth,?_,?_⟩
  · intro i
    cases s : b i
    · exact decide_eq_false (fun p => by have a := (forced cs b t i).mp p; rw [s] at a; cases a)
    exact decide_eq_true ((forced cs b t i).mpr s)
  intro j hj
  obtain ⟨i,k,hi,hk,e⟩ := clause_enter h hj
  refine ⟨i,hi,?_⟩
  rcases propagate h hi hk with p|p
  · have t : truth i=true := decide_eq_true p.1
    rw [t]
    rcases e with a|b
    · exact a.2
    · cases h.leaves b.1 p.2.2
  · have t : truth i=false := decide_eq_false (h.noBack p.1)
    rw [t]
    rcases e with a|b
    · cases h.leaves a.1 p.2.1
    · exact b.2


theorem compile_iff : Hamiltonian (pool cs q) (compiled (whole cs q) (cut cs true b)) ↔
    Accept cs b := by
  refine ⟨?_,compile_yes cs b⟩
  intro p
  obtain ⟨R,h⟩ := flow_of_hamilton (whole_ok cs q) (cut_net cs b) p
  exact decoded cs b h

end LoopLock.Quant
#print axioms LoopLock.Quant.compile_iff

