-- SPDX-License-Identifier: MIT
-- 由给定原位值直接构造比较链和拆句辅助位。未通过一致性检验的输入无需求解原公式。
import LoopQMDef
namespace LoopLock.Quant.Middle
open Guard (Val hamming count count_cut count_congr count_const)
open SAT (Raw Clause Literal Three)
set_option maxHeartbeats 900000
variable {q d : Nat}

def live (y : Guard.Word (dim q d)) : Nat → Bool
  | 0 => true
  | j+1 => live y j && decide (Guard.get y j=expected d (read y) j)

def route (y : Guard.Word (dim q d)) (j : Nat) (b : Bool) :=
  live y j && decide (Guard.get y (j%q)=b)

def gates (y : Guard.Word (dim q d)) (i : Nat) :=
  if i%2=0 then live y (i/2) else route y (i/2) false

def aux (cs : Raw) (y : Guard.Word (dim q d)) (v : Val) (i : Nat) :=
  if i<dim q d then route y i true
  else Guard.pick cs v (live y (dim q d)) (i-dim q d)

def extended (y : Guard.Word (dim q d)) (i : Fin (Guard.width q (dim q d))) :=
  Guard.get y i.val

def witness (cs : Raw) (y : Guard.Word (dim q d)) (v : Val) :=
  Guard.pack (extended y) v (gates y) (aux cs y v)

theorem live_iff (y : Guard.Word (dim q d)) (k : Nat) :
    live y k=true ↔ ∀ j, j<k → Guard.get y j=expected d (read y) j := by
  induction k with
  | zero => simp [live]; intro j h; omega
  | succ k ih =>
    rw [live,Bool.and_eq_true,decide_eq_true_eq,ih]
    constructor
    · rintro ⟨a,b⟩ j m
      by_cases h : j=k
      · subst j; exact b
      exact a j (by omega)
    exact fun h => ⟨fun j m => h j (by omega),h k (by omega)⟩

variable (cs : Raw) (y : Guard.Word (dim q d)) (v : Val)

theorem gate_val (j : Nat) :
    witness cs y v (gate j)=live y j := by
  rw [witness,gate,Guard.pack_flag,gates,if_pos (by omega),show 2*j/2=j by omega]

theorem arm_val {j : Nat} (h : j<dim q d) (b : Bool) :
    witness cs y v (arm j b)=route y j b := by
  cases b with
  | false =>
    change witness cs y v (Guard.flag (2*j+1))=_
    rw [witness,Guard.pack_flag,gates,if_neg (by omega),show (2*j+1)/2=j by omega]
  | true =>
    change witness cs y v (Guard.helper j)=_
    rw [witness,Guard.pack_helper,aux,if_pos h]

theorem input_val (e : ∀ i : Fin q, v i.val=read y i) (j : Nat) (m : j<dim q d) :
    witness cs y v j=Guard.get y j := by
  have z : j<Guard.width q (dim q d) := by unfold Guard.width; omega
  exact Guard.pack_input (extended y) v (gates y) (aux cs y v)
    (fun i => e i) ⟨j,z⟩

theorem checks (hd : 1≤d) (e : ∀ i : Fin q, v i.val=read y i) (j : Nat)
    (t : j<dim q d) (b : Bool) : Check (witness cs y v) q d j b := by
  have m := valid_mod t
  have l := dim_lb q hd
  have z : j%q<dim q d := by unfold dim; omega
  rw [Check,gate_val,input_val _ _ _ e _ z,arm_val _ _ _ t,
       input_val _ _ _ e _ t,gate_val,live,route]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨fun a b => ⟨a,b⟩,?_⟩
  rintro ⟨a,p⟩ k
  rw [expected_at _ t,p]
  exact ⟨a,k⟩

theorem chain_ok (hd : 1≤d) (e : ∀ i : Fin q, v i.val=read y i)
    (k : Nat) (u : k≤dim q d) : Valid (chain q d k) (witness cs y v) := by
  induction k with
  | zero =>
    refine (Guard.valid_cons _ _ _).mpr ⟨⟨(gate 0,true),List.mem_cons_self _ _,?_⟩,
      fun _ h => by cases h⟩
    exact gate_val cs y v 0
  | succ k ih =>
    exact (chain_step _ _ _ _).mpr ⟨ih (by omega),checks cs y v hd e k (by omega)⟩

theorem body_cert {w : Val} (orig : ∀ z, w (Guard.orig q (dim q d) z)=v z)
    (fin : w (gate (dim q d))=live y (dim q d)) {k : Nat}
    (use : live y (dim q d)=true → Valid cs v)
    (help : ∀ j c, cs.get? j=some c →
      w (Guard.helper (k+j))=(live y (dim q d) && Guard.satBit v (c.drop 1))) :
    Valid (Guard.body q (dim q d) k cs) w := by
  induction cs generalizing k with
  | nil => exact fun _ h => nomatch h
  | cons c cs ih =>
    have head := help 0 c rfl
    rw [Nat.add_zero] at head
    have tail := ih (k:=k+1)
      (fun a => ((Guard.valid_cons _ _ _).mp (use a)).2) (by
        intro j t e
        rw [show k+1+j=k+(j+1) by omega]
        exact help _ t e)
    rw [Guard.body,Guard.valid_cons,Guard.valid_cons,Guard.left,Guard.right,Guard.holds_cons,
      Guard.holds_cons,Guard.holds_cons,Guard.holds_lift,Guard.holds_lift]
    have o : (fun z => w (Guard.orig q (dim q d) z))=v := funext orig
    unfold gate at fin
    simp only [o,fin,head]
    refine ⟨?_,?_,tail⟩
    · cases a : live y (dim q d)
      · exact .inl rfl
      rcases (Guard.holds_split _ _).mp (((Guard.valid_cons _ _ _).mp (use a)).1) with m|m
      · exact .inr (.inr m)
      exact .inr (.inl ((Guard.satBit_iff _ _).mpr m))
    cases b : Guard.satBit v (c.drop 1) with
    | false => exact .inl (by simp)
    | true => exact .inr ((Guard.satBit_iff _ _).mp b)

theorem witness_ok (hd : 1≤d) (e : ∀ i : Fin q, v i.val=read y i)
    (h : Matches y → Valid cs v) :
    (∀ i : Fin (dim q d), witness cs y v i.val=y i) ∧ Valid (wrap cs q d) (witness cs y v) := by
  refine ⟨?_,(Guard.valid_cat _ _ _).mpr ⟨chain_ok cs y v hd e _ (Nat.le_refl _),?_⟩⟩
  · intro i
    rw [input_val _ _ _ e _ i.isLt,Guard.get,dif_pos i.isLt]
  apply body_cert cs y v (w:=witness cs y v) (Guard.pack_orig _ _ _ _) (gate_val cs y v _)
    (fun a => h ((live_iff y _).mp a))
  intro j c t
  rw [witness,Guard.pack_helper,aux,if_neg (by omega),
    show dim q d+j-dim q d=j by omega,Guard.pick,t]

end LoopLock.Quant.Middle
#print axioms LoopLock.Quant.Middle.witness_ok

