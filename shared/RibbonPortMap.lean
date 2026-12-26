-- SPDX-License-Identifier: MIT
-- 去掉交换层后，剩余起点正好可嵌回原层。被抽出的两个起点直接到首框北、东侧。
import RibbonBridge
import RibbonLayerFacts
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace RibbonLayout.Bridge
open TileCharge Path
variable {m i h c j : Nat} {cs : List Nat} {k : Fin 4} {a b : Bool} {s t : Port}

theorem Schedule.head (g : Schedule m (c::cs)) : c+2≤m := g _ (by simp)
theorem Schedule.tail (g : Schedule m (c::cs)) : Schedule m cs :=
  fun x hx => g x (List.mem_cons.mpr (Or.inr hx))

def inCol (c : Nat) (b : Bool) := if b then c else c+1
def inLeg (b : Bool) := if b then Leg.enterA else Leg.enterB
def gate (c : Nat) (b : Bool) := Port.frame (inCol c b)
def lift (c : Nat) : Port → Port
  | .frame j =>
    if j=c then .box 0 false else if j=c+1 then .box 0 true else .frame j
  | .box r b => .box (r+1) b

theorem split_port (c : Nat) (s : Port) :
    (∃ b, s=gate c b) ∨ (∃ u, s=lift c u) := by
  cases s with
  | frame j =>
    by_cases a : j=c
    · subst j; exact Or.inl ⟨true,rfl⟩
    by_cases b : j=c+1
    · subst j; exact Or.inl ⟨false,rfl⟩
    exact Or.inr ⟨.frame j,by simp [lift,a,b]⟩
  | box h b =>
    cases h with
    | zero =>
      right; refine ⟨.frame (outCol c b),?_⟩
      cases b <;> simp [outCol,lift,show c+1≠c by omega]
    | succ h => exact Or.inr ⟨.box h b,rfl⟩

theorem gate_valid (h : c+2≤m) (n : Nat) (b : Bool) : (gate c b).Valid m n := by
  cases b <;> simp [gate,inCol,Port.Valid] <;> omega

theorem lift_valid (g : c+2≤m) (s : Port) (n : Nat) :
    (lift c s).Valid m (n+1) ↔ s.Valid m n := by
  cases s with
  | frame j =>
    by_cases a : j=c
    · subst j; simp [lift,Port.Valid]; omega
    by_cases e : j=c+1
    · subst j; simp [lift,Port.Valid,show c+1≠c by omega]; omega
    simp [lift,Port.Valid,a,e]
  | box h b => simp [lift,Port.Valid]; omega

theorem shift_valid (s : Port) (m n : Nat) :
    s.up.Valid m (n+1) ↔ s.Valid m n := by
  cases s <;> simp [Port.up,Port.Valid] <;> omega

theorem target_gate (c : Nat) (cs : List Nat) (b : Bool) :
    target (c::cs) (gate c b)=.box 0 b := by
  cases b <;> simp [target,first,gate,inCol,show c+1≠c by omega]

theorem target_lift (c : Nat) (cs : List Nat) (s : Port) :
    target (c::cs) (lift c s)=(target cs s).up := by
  cases s with
  | frame j =>
    by_cases a : j=c
    · subst j; simp [lift,target,outCol]
    by_cases d : j=c+1
    · subst j; simp [lift,target,outCol,show c+1≠c by omega]
    simp [lift,target,first,a,d]
  | box h b => rfl

theorem up_inj (e : s.up=t.up) : s=t := by
  cases s <;> cases t <;> simp [Port.up] at e ⊢ <;> assumption
theorem up_ne (s : Port) (b : Bool) : s.up≠.box 0 b := by
  cases s <;> simp [Port.up]
theorem target_valid (g : Schedule m cs) (h : s.Valid m cs.length) :
    (target cs s).Valid m cs.length := by
  induction cs generalizing s with
  | nil => cases s <;> simp_all [target,first,Port.Valid,Nat.not_lt_zero]
  | cons c cs ih =>
    rcases split_port c s with ⟨b,rfl⟩|⟨t,rfl⟩
    · rw [target_gate]; exact Nat.succ_pos _
    rw [target_lift,List.length_cons,shift_valid]
    exact ih g.tail ((lift_valid g.head _ _).mp h)

theorem target_inj (g : Schedule m cs) (hs : s.Valid m cs.length)
    (ht : t.Valid m cs.length) (e : target cs s=target cs t) : s=t := by
  induction cs generalizing s t with
  | nil => cases s <;> cases t <;> simp_all [target,first,Port.Valid,Nat.not_lt_zero]
  | cons c cs ih =>
    rcases split_port c s with ⟨a,rfl⟩|⟨u,rfl⟩ <;>
      rcases split_port c t with ⟨b,rfl⟩|⟨v,rfl⟩
    · rw [target_gate,target_gate] at e
      exact congrArg (gate c) (Port.box.inj e).2
    · rw [target_gate,target_lift] at e; exact False.elim (up_ne _ _ e.symm)
    · rw [target_lift,target_gate] at e; exact False.elim (up_ne _ _ e)
    · rw [target_lift,target_lift] at e
      exact congrArg (lift c) (ih g.tail ((lift_valid g.head _ _).mp hs)
        ((lift_valid g.head _ _).mp ht) (up_inj e))

theorem target_onto (g : Schedule m cs) (ht : t.Valid m cs.length) :
    ∃ s, s.Valid m cs.length ∧ target cs s=t := by
  induction cs generalizing t with
  | nil =>
    cases t with
    | frame j => exact ⟨.frame j,ht,rfl⟩
    | box h b => simp [Port.Valid,Nat.not_lt_zero] at ht
  | cons c cs ih =>
    have rest : ∀ u : Port, u.Valid m cs.length →
        ∃ s, s.Valid m (c::cs).length ∧ target (c::cs) s=u.up := by
      intro u hu
      obtain ⟨s,hs,e⟩ := ih g.tail hu
      exact ⟨lift c s,(lift_valid g.head _ _).mpr hs,by rw [target_lift,e]⟩
    cases t with
    | frame j => exact rest (.frame j) ht
    | box h b =>
      cases h with
      | zero => exact ⟨gate c b,gate_valid g.head _ _,target_gate _ _ _⟩
      | succ h => exact rest (.box h b) ((shift_valid (.box h b) _ _).mp ht)

@[simp] theorem col_zero (c : Nat) (cs : List Nat) : col (c::cs) 0=c := rfl
@[simp] theorem col_step (c h : Nat) (cs : List Nat) : col (c::cs) (h+1)=col cs h := rfl
theorem targetAt_up (i c : Nat) (cs : List Nat) (k : Fin 4) (s : Port) :
    targetAt i (c::cs) k s.up=targetAt (i+1) cs k s := by
  cases s with
  | frame j => simp [targetAt,Port.up,show i+(cs.length+1)=i+1+cs.length by omega]
  | box h b => simp [targetAt,Port.up,show i+(h+1)=i+1+h by omega]

theorem sourceAt_box (i c h : Nat) (cs : List Nat) (k : Fin 4) (b : Bool) :
    sourceAt i (c::cs) k (lift c (.box h b))=sourceAt (i+1) cs k (.box h b) := by
  simp [sourceAt,lift,show i+(h+1)=i+1+h by omega]

theorem sourceAt_frame (i c j : Nat) (cs : List Nat) (k : Fin 4) :
    sourceAt i (c::cs) k (lift c (.frame j))=Leg.src i c k (Leg.output c j) := by
  by_cases a : j=c
  · subst j; simp [lift,sourceAt,Leg.output,Leg.src]
  by_cases b : j=c+1
  · subst j; simp [lift,sourceAt,Leg.output,Leg.src,show c+1≠c by omega]
  simp [lift,sourceAt,Leg.output,Leg.src,a,b]

theorem local_gate (i c : Nat) (cs : List Nat) (k : Fin 4) (b : Bool) :
    localPath k i (c::cs) (gate c b)=Leg.piece i c k (inLeg b) := by
  cases b <;> simp [localPath,run,gate,inCol,inLeg,show c+1≠c by omega]

theorem local_box (i c h : Nat) (cs : List Nat) (k : Fin 4) (b : Bool) :
    localPath k i (c::cs) (lift c (.box h b))=localPath k (i+1) cs (.box h b) := rfl

theorem local_frame (i c j : Nat) (cs : List Nat) (k : Fin 4) :
    localPath k i (c::cs) (lift c (.frame j))=
      (Leg.piece i c k (Leg.output c j)).join (localPath k (i+1) cs (.frame j)) := by
  by_cases a : j=c
  · subst j; simp [lift,localPath,Leg.output,outLeg,outCol]
  by_cases b : j=c+1
  · subst j; simp [lift,localPath,Leg.output,show c+1≠c by omega,outLeg,outCol]
  simp [localPath,lift,run,Leg.output,a,b]

theorem sourceAt_gate (i c : Nat) (cs : List Nat) (k : Fin 4) (b : Bool) :
    sourceAt i (c::cs) k (gate c b)=Leg.src i c k (inLeg b) := by cases b <;> rfl
theorem targetAt_gate (i c : Nat) (cs : List Nat) (k : Fin 4) (b : Bool) :
    targetAt i (c::cs) k (.box 0 b)=Leg.dst i c k (inLeg b) := by
  cases b <;> simp [targetAt,inLeg,Leg.dst]

theorem in_enabled (c : Nat) (b : Bool) : (inLeg b).enabled c := by cases b <;> exact True.intro
theorem in_ne (c j : Nat) (b : Bool) : inLeg b ≠ Leg.output c j := by
  unfold Leg.output
  split
  · cases b <;> simp [inLeg]
  split <;> cases b <;> simp [inLeg]

theorem output_inj {u : Nat} (e : Leg.output c j=Leg.output c u) : j=u := by
  have h := congrArg (Leg.dst 0 c 0) e
  rw [Leg.dst_output,Leg.dst_output] at h
  exact (seam_inj h).1

end RibbonLayout.Bridge
#print axioms RibbonLayout.Bridge.target_inj
#print axioms RibbonLayout.Bridge.target_onto
