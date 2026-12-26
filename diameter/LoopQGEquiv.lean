-- SPDX-License-Identifier: MIT
-- 输入的控制尾恰为 0^r1^r 时依次推出全部标志位。其他输入的末标志为假，主体自动满足。
import LoopQGAssign
namespace LoopLock.Quant.Guard
open Network Sparse
open SAT (Raw Clause Literal Three)
set_option maxHeartbeats 900000
variable {q r : Nat}

theorem holds_test (v : Val) (q r j : Nat) :
    holds v (test q r j) ↔
      (v (flag j)=true → v (guardBit q j)=mark r j → v (flag (j+1))=true) := by
  simp only [test,holds_cons]
  have z : ¬holds v [] := by simp [holds]
  cases v (flag j) <;> cases v (guardBit q j) <;> cases mark r j <;>
    cases v (flag (j+1)) <;> simp [z]

theorem push_guards (y : Word (width q r)) {v : Val}
    (e : ∀ i : Fin (width q r), v i.val=y i)
    (a : Active y) (k : Nat) (u : k≤2*r) (h : Valid (guards q r k) v) :
    v (flag k)=true := by
  induction k with
  | zero =>
    obtain ⟨p,m,t⟩ := h _ (List.mem_cons_self _ _)
    have eq : p=(flag 0,true) := by simpa using m
    subst p; exact t
  | succ k ih =>
    obtain ⟨t,b⟩ := (valid_cons _ _ _).mp h
    apply (holds_test _ _ _ _).mp t (ih (by omega) b)
    have lt : k<2*r := by omega
    have c := a k lt
    rw [token,dif_pos lt] at c
    exact (e (high q ⟨k,lt⟩)).trans c

theorem fill_guards (y : Word (width q r)) (v : Val) (s : Nat → Bool)
    (k : Nat) (u : k≤2*r) : Valid (guards q r k) (pack y v (passed y) s) := by
  induction k with
  | zero =>
    refine (valid_cons _ _ _).mpr ⟨⟨(flag 0,true),List.mem_cons_self _ _,?_⟩,
      fun _ h => by cases h⟩
    exact pack_flag y v (passed y) s 0
  | succ k ih =>
    refine (valid_cons _ _ _).mpr ⟨(holds_test _ _ _ _).mpr ?_,ih (by omega)⟩
    rw [pack_flag,pack_token _ _ _ _ _ (by omega),pack_flag,passed]
    intro a b
    simp [a,b]

theorem extract {v : Val} {cs : Raw} (q r k : Nat) (t : v (flag (2*r))=true)
    (h : Valid (body q r k cs) v) : Valid cs (fun z => v (orig q r z)) := by
  induction cs generalizing k with
  | nil => exact fun _ m => nomatch m
  | cons c cs ih =>
    rw [body,valid_cons,valid_cons,left,right,holds_cons,holds_cons,holds_cons,
      holds_lift,holds_lift] at h
    refine (valid_cons _ _ _).mpr ⟨(holds_split _ _).mpr ?_,ih _ h.2.2⟩
    rcases h.1 with a|a|a
    · exact False.elim (Bool.noConfusion (a.symm.trans t))
    · rcases h.2.1 with b|b
      · exact False.elim (Bool.noConfusion (b.symm.trans a))
      exact .inr b
    exact .inl a

theorem fill_body (y : Word (width q r)) (v : Val) {cs : Raw} {k : Nat} {s : Nat → Bool}
    (use : passed y (2*r)=true → Valid cs v)
    (aux : ∀ j c, cs.get? j=some c → s (k+j)=(passed y (2*r) && satBit v (c.drop 1))) :
    Valid (body q r k cs) (pack y v (passed y) s) := by
  induction cs generalizing k with
  | nil => exact fun _ h => nomatch h
  | cons c cs ih =>
    have head := aux 0 c rfl
    rw [Nat.add_zero] at head
    have tail := ih (k:=k+1)
      (fun a => ((valid_cons _ _ _).mp (use a)).2) (by
        intro j t e
        rw [show k+1+j=k+(j+1) by omega]
        exact aux _ t e)
    rw [body,valid_cons,valid_cons,left,right,holds_cons,holds_cons,holds_cons,
      holds_lift,holds_lift]
    have o : (fun z => pack y v (passed y) s (orig q r z))=v :=
      funext (pack_orig y v (passed y) s)
    simp only [o,pack_flag,pack_helper,head]
    refine ⟨?_,?_,tail⟩
    · cases a : passed y (2*r)
      · exact .inl rfl
      rcases (holds_split _ _).mp (((valid_cons _ _ _).mp (use a)).1) with m|m
      · exact .inr (.inr m)
      exact .inr (.inl ((satBit_iff _ _).mpr m))
    cases b : satBit v (c.drop 1) with
    | false => exact .inl (by simp)
    | true => exact .inr ((satBit_iff _ _).mp b)

theorem witness_ok (cs : Raw) (y : Word (width q r)) (v : Val)
    (e : ∀ i : Fin q, v i.val=read y i) (h : Active y → Valid cs v) :
    (∀ j : Fin (width q r), witness cs y v j.val=y j) ∧ Valid (wrap cs q r) (witness cs y v) := by
  refine ⟨pack_input y v _ _ e,(valid_cat _ _ _).mpr ⟨fill_guards _ _ _ _ (Nat.le_refl _),?_⟩⟩
  apply fill_body _ _ (fun m => h ((passed_iff y (2*r)).mp m))
  intro j c t
  simp [pick,t]

theorem automatic (cs : Raw) (y : Word (width q r)) (h : ¬Active y) :
    (∀ j : Fin (width q r), witness cs y (fill (read y)) j.val=y j) ∧
      Valid (wrap cs q r) (witness cs y (fill (read y))) :=
  witness_ok cs y _ (fill_ok _) (fun a => (h a).elim)

theorem accepts (cs : Raw) (y : Word (width q r)) :
    Accept (wrap cs q r) y ↔ (Active y → Accept cs (read y)) := by
  constructor
  · rintro ⟨v,e,m⟩ a
    obtain ⟨u,b⟩ := (valid_cat _ _ _).mp m
    have t := push_guards y e a _ (Nat.le_refl _) u
    refine ⟨_,?_,extract q r 0 t b⟩
    intro i
    rw [orig_low]
    exact e (low r i)
  intro h
  by_cases a : Active y
  · obtain ⟨v,e,u⟩ := h a
    exact ⟨_,witness_ok cs y v e (fun _ => u)⟩
  exact ⟨_,automatic cs y a⟩

end LoopLock.Quant.Guard
#print axioms LoopLock.Quant.Guard.accepts
#print axioms LoopLock.Quant.Guard.automatic

