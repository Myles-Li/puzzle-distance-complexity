-- SPDX-License-Identifier: MIT
-- 免费的一步接近一个旧目标，旧牌增距记两步，新牌的任何移动记一步。
import PadMiddleBase
import PadLogProof
open ClearRows Parking OptimalSearch Belt.Reversed
open OptimalSearch.Sliding.Hard (Filled advance)
namespace MDPad
set_option maxHeartbeats 1400000
variable {n t k j s u : Nat} {X : Normal n} {l L : List (Number n)}
  {U V A B : Normal (n+t)} {i d : Number n}

def fee (n t : Nat) (U : Normal (n+t)) (i : Number n) :=
  Geo.weight (rowGoal n) (crop n t U) i

inductive Invoice {n t : Nat} (U : Normal (n+t)) :
    Nat → Normal (n+t) → List (Number n) → Nat → Prop
  | root : Invoice U 0 U [] 0
  | good {s A B l u i} (p : Invoice U s A l u) (e : RealEdge (n+t) A B)
      (hit : A.1 (lift t i)=B.2) (drop : fee n t B i+1=fee n t A i) :
      Invoice U (s+1) B l u
  | bad {s A B l u i} (p : Invoice U s A l u) (e : RealEdge (n+t) A B)
      (hit : A.1 (lift t i)=B.2) (rise : fee n t A i+1=fee n t B i) :
      Invoice U (s+1) B (i::l) u
  | other {s A B l u j} (p : Invoice U s A l u) (e : RealEdge (n+t) A B)
      (hit : A.1 j=B.2) (out : ¬Regular n t j) :
      Invoice U (s+1) B l (u+1)

theorem fee_lift (A : Normal (n+t)) (i : Number n) :
    fee n t A i=Geo.weight (rowGoal (n+t)) A (lift t i) := by
  simp only [fee,crop,Geo.weight,rowGoal,cell_lift,Geo.md,up,down]
  omega

theorem issue (n t : Nat) {U V : Normal (n+t)}
    (w : Walk (RealEdge (n+t)) U s V) : ∃ l u, Invoice (n:=n) (t:=t) U s V l u := by
  induction w with
  | root => exact ⟨_,_,.root⟩
  | snoc _ e ih =>
    obtain ⟨l,u,p⟩ := ih
    obtain ⟨j,h⟩ := e.2.2.2.2
    by_cases a : Regular n t j
    · obtain ⟨i,rfl⟩ : ∃ i, lift t i=j := ⟨_,old_of_regular a⟩
      rcases log_shift e h (cell (n+t) (lift t i)) with r|r
      · exact ⟨_,_,.bad p e h (by rw [fee_lift,fee_lift]; exact r)⟩
      exact ⟨_,_,.good p e h (by rw [fee_lift,fee_lift]; exact r)⟩
    exact ⟨_,_,.other p e h a⟩

theorem alone {j : Number (n+t)} (o : ¬Regular n t j) (i : Number n) :
    lift t i≠j := fun q => o (q ▸ regular_lift _ _)

theorem fee_other (e : RealEdge (n+t) A B) {j : Number (n+t)} (h : A.1 j=B.2)
    (o : ¬Regular n t j) (i : Number n) : fee n t B i=fee n t A i := by
  rw [fee_lift,fee_lift,Geo.weight,log_still e h (alone o i)]
  rfl

theorem fee_still (e : RealEdge (n+t) A B) (h : A.1 (lift t i)=B.2)
    (ne : d≠i) : fee n t B d=fee n t A d := by
  rw [fee_lift,fee_lift,Geo.weight,log_still e h (mt (lift_inj _ _) ne)]
  rfl

theorem pay_old (e : RealEdge (n+t) A B) (h : A.1 (lift t i)=B.2) :
    debt n t A+fee n t B i=debt n t B+fee n t A i := by
  apply Belt.transfer _ _ _ (Geo.clean_labels n) i (Geo.complete_labels n i)
  intro d ne; exact (fee_still e h ne).symm

theorem Invoice.tally (p : Invoice U s V l u) :
    s+debt n t V=debt n t U+2*l.length+u := by
  induction p with
  | root => simp
  | good _ e h _ ih => have := pay_old e h; omega
  | bad _ e h _ ih => have := pay_old e h; rw [List.length_cons]; omega
  | @other s A B l u j _ e h o ih =>
    have eq : fee n t B=fee n t A := funext (fee_other e h o)
    have a : debt n t B=debt n t A := by
      change total ((Geo.labels n).map (fee n t B))=total ((Geo.labels n).map (fee n t A))
      rw [eq]
    omega

#print axioms Invoice.tally
end MDPad

