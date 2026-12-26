-- SPDX-License-Identifier: MIT
-- 任意选择下的普通拼图都可解。最短长度等于统一阈值或多两步。
import UncertainTrace
namespace LoopLock.Family.Net
set_option maxHeartbeats 900000
variable {I : Type} {G : Net I} {x y : I → Bool}

def Takes (n : Int) (P : Board) (k : Int) : Prop :=
  AtMost n P k ∧ ∀ w, Legal n w → Solves n P w → k≤(w.length : Int)

theorem lower (h : G.Sound) (a : G.light) (x : I → Bool)
    {w : Word} (legal : Legal G.side w) (done : Solves G.side (G.board x) w)
    (few : (w.length : Int)<G.K+2) :
    G.K≤(w.length : Int) ∧ Hamiltonian G.vs (G.edges x) := by
  have r := read_short h a x legal.undo_legal (done.reach (valid h a x))
  rw [undo_len] at r
  exact r few

theorem upper2 (h : G.Sound) (a : G.light) (x : I → Bool) :
    AtMost G.side (G.board x) (G.K+2) := by
  obtain ⟨pi,ord,p⟩ := h.backup x
  obtain ⟨v,w,l⟩ := slide h a x ord
  exact ⟨_,v,w,by omega⟩

theorem solves (h : G.Sound) (a : G.light) (x : I → Bool) :
    Reachable G.side (G.board x) := by
  obtain ⟨w,p,q,_⟩ := upper2 h a x
  exact ⟨_,w,p,q,rfl⟩

theorem upper1 (h : G.Sound) (a : G.light) (x : I → Bool)
    (sat : Hamiltonian G.vs (G.edges x)) :
    AtMost G.side (G.board x) G.K := by
  obtain ⟨pi,ord,p⟩ := sat
  obtain ⟨v,w,l⟩ := slide h a x ord
  rw [(pieces_one _ _).mpr p] at l
  exact ⟨_,v,w,by omega⟩

theorem below (h : G.Sound) (a : G.light) (x : I → Bool) :
    AtMost G.side (G.board x) G.K ↔ Hamiltonian G.vs (G.edges x) := by
  refine ⟨?_,upper1 h a x⟩
  rintro ⟨w,p,q,b⟩
  exact (lower h a x p q (by omega)).2

theorem low (h : G.Sound) (a : G.light) (x : I → Bool)
    (sat : Hamiltonian G.vs (G.edges x)) : Takes G.side (G.board x) G.K := by
  refine ⟨upper1 h a x sat,?_⟩
  intro w p q
  by_cases s : (w.length : Int)<G.K+2
  · exact (lower h a x p q s).1
  omega

theorem high (h : G.Sound) (a : G.light) (x : I → Bool)
    (unsat : ¬ Hamiltonian G.vs (G.edges x)) : Takes G.side (G.board x) (G.K+2) := by
  refine ⟨upper2 h a x,?_⟩
  intro w p q
  have n := mt (fun s => (lower h a x p q s).2) unsat
  omega

theorem budget_nonnegative (h : G.Sound) : 0≤G.K := by
  have l (b : List Int) : 0≤isum G.earn b+(b.length : Int) := by
    induction b with
    | nil => simp [isum]
    | cons u b ih =>
      have z := pos_degree (G.tabs (no I)) u
      rw [isum,earn,List.length_cons]
      omega
  have a := l G.base
  have t : isum G.earn G.pins=(G.pins.length : Int) := by
    rw [isum_ext (g:=fun _ => 1) (fun _ m => unit_earn h m),isum_const,Int.mul_one]
  rw [K,H,blocks,absolute,vs,isum_cat,t]; omega

#print axioms low
#print axioms high
#print axioms below
end LoopLock.Family.Net

