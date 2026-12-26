-- 保持每张牌逻辑坐标不变的换期。只在实格位置变化时付大额费用。
import sparse.RatedDual
namespace Rated
open SlideCore SlideNet RatedLine SharedLine.Spot
open SharedLine (Spot total total_mono)

def change (n N H V t : Nat) (g f : Stage) (price : Nat) :=
  (g.h=f.h ∧ g.v=f.v ∧ g.blank t=f.blank t) ∨
  ∃ σ : Board, ∃ a b : Cell, ExactShift.Regular n σ ∧ σ (g.blank t)=f.blank t ∧
    inside n a ∧ inside n b ∧ f.blank t≠a ∧ f.blank t≠b ∧ a≠b ∧
    4000000*(Freight.mass n σ+n*n) ≤ price ∧
    (∀ x, Valid N H x → σ (g.h x)=f.h x ∧ f.h x≠a ∧ f.h x≠b) ∧
    (∀ x, Valid N V x → σ (g.v x)=f.v x ∧ f.v x≠a ∧ f.v x≠b)

variable {n N H V K a t price : Nat} {safe : Cell → Prop} {S T : Rate}
  {sh sv : Spec} {dh dv : Nat → Nat} {h v : Map} {g f : Stage} {A B C D : Board}
  {goods : Nat → Cell}

theorem change_run (hn : 5 ≤ n) (w : Good n N H V safe sh dh sv dv a g)
    (ip : inside n (g.blank t)) (ht : t≤N)
    (sw : change n N H V t g f price)
    (old : Cargo sh dh sv dv g.h g.v goods (N-t) t A) :
    ∃ B, Run n A B (g.blank t) (f.blank t) price ∧ Cargo sh dh sv dv f.h f.v goods (N-t) t B := by
  rcases sw with eq | ⟨σ,u,v,r,eb,iu,iv,bu,bv,uv,cost,mh,mv⟩
  · rw [←eq.1,←eq.2.1,←eq.2.2]
    exact ⟨A,.stop ip,old⟩
  obtain ⟨D,run,move⟩ := ExactShift.relocate hn r ip eb iu iv bu bv uv A
  refine ⟨D,run.weaken cost,?_,?_⟩
  · intro j hj
    have ok := pos_valid w.horiz.bounds (x:=slot j) (show j<N by omega) (show N-t≤N by omega)
    obtain ⟨eq,n1,n2⟩ := mh _ ok
    rw [←eq,move _ (eq.symm ▸ n1) (eq.symm ▸ n2),old.waiting _ hj]
  · intro j hj
    have ok := pos_valid w.vert.bounds (x:=slot j) (show j<N by omega) ht
    obtain ⟨eq,n1,n2⟩ := mv _ ok
    rw [←eq,move _ (eq.symm ▸ n1) (eq.symm ▸ n2),old.shipped _ hj]

structure Schedule (n N H V : Nat) (safe : Cell → Prop)
    (sh : Spec) (dh : Nat → Nat) (sv : Spec) (dv : Nat → Nat)
    (G : Nat → Stage) (extra : Nat → Nat) : Prop where
  size : 5≤n
  began : inside n ((G 0).blank 0)
  mode : ∀ t, t<N → Good n N H V safe sh dh sv dv t (G t)
  trans : ∀ t, t<N → change n N H V (t+1) (G t) (G (t+1)) (extra t)

theorem pipeline {G : Nat → Stage} {extra : Nat → Nat}
    (w : Schedule n N H V safe sh dh sv dv G extra)
    (start : ∀ j, j < N → A ((G 0).h (pos sh dh N (slot j))) = goods (N-1-j)) :
    ∃ D, Run n A D ((G 0).blank 0) ((G N).blank N)
      (total N (fun t => eventCost 2992 N sh dh sv dv (G t) t + extra t)) ∧
      ∀ j, j < N → D ((G N).v (pos sv dv N (slot j))) = goods j := by
  have ind : ∀ t, t ≤ N → ∃ D, Run n A D ((G 0).blank 0) ((G t).blank t)
      (total t (fun t => eventCost 2992 N sh dh sv dv (G t) t + extra t)) ∧
      Cargo sh dh sv dv (G t).h (G t).v goods (N-t) t D := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨A,.stop w.began,?_,?_⟩
      · simpa using start
      · intro j hj; omega
    | succ t ih =>
      intro ht
      obtain ⟨B,r,hb⟩ := ih (by omega)
      rw [show N-t = N-(t+1)+1 by omega] at hb
      obtain ⟨C,step,hc⟩ := actual_event (w.mode t ht)
        (show t+(N-(t+1))+1 = N from by omega) hb
      obtain ⟨D,post,ok⟩ := change_run w.size (w.mode t ht) step.dst ht (w.trans t ht) hc
      exact ⟨D,r.trans (step.trans post),ok⟩
  obtain ⟨D,r,done⟩ := ind N (by omega)
  exact ⟨D,r,done.shipped⟩

#print axioms change_run
#print axioms pipeline
end Rated
