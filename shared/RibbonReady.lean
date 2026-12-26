-- SPDX-License-Identifier: MIT
-- 并列待处理带的归纳不变量。右端下框标签固定，左端可为新发出的翼。
import RibbonLead
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
namespace Weave
open RibbonLayout.Bridge
variable {C : Type} {top bottom : Ribbon.Port C → Nat} {cs ys : List Nat}
  {m i c j h n : Nat} {u v w : Tip C} {a b : Bool}
variable {t z : Ribbon.Port C} {src dst l r : List (Ribbon.Port C)}
  {bs ls rs : List (Band C)} {xs : List (Ribbon.Swap (Ribbon.Port C))}
  {script : Ribbon.Script}

inductive Ready (top : Ribbon.Port C → Nat) (m : Nat) (cs : List Nat)
    (i : Nat) (ys : List Nat) : Nat → List (Ribbon.Port C) → List (Band C) → Prop
  | nil (j) : Ready top m cs i ys j [] []
  | cons {j u x r rs}
      (head : Feeds top m cs i ys j (.cap u))
      (tail : Ready top m cs i ys (j+1) r rs) :
      Ready top m cs i ys j (x::r) ((u,.frame x)::rs)

theorem Ready.len (a : Ready top m cs i ys j src bs) : bs.length=src.length := by
  induction a with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem Ready.split (a : Ready top m cs i ys j (l++r) bs) :
    ∃ ls rs, bs=ls++rs ∧ Ready top m cs i ys j l ls ∧ Ready top m cs i ys (j+l.length) r rs := by
  induction l generalizing bs j with
  | nil => exact ⟨[],bs,rfl,.nil _,a⟩
  | cons x l ih =>
    rw [List.cons_append] at a
    cases a with
    | @cons j u _ _ rs h t =>
      obtain ⟨p,q,rfl,head,tail⟩ := ih t
      exact ⟨(u,.frame x)::p,q,rfl,.cons h head,by
        rw [List.length_cons,show j+(l.length+1)=j+1+l.length by omega]
        exact tail⟩

theorem Ready.append (a : Ready top m cs i ys j l ls) (b : Ready top m cs i ys (j+l.length) r rs) :
    Ready top m cs i ys j (l++r) (ls++rs) := by
  induction a with
  | nil => exact b
  | @cons j u x l ls h _ ih =>
    exact .cons h (ih (by
      rw [List.length_cons,show j+(l.length+1)=j+1+l.length by omega] at b
      exact b))

theorem Ready.beyond (a : Ready top m cs i (c::ys) j src bs) (e : c+2≤j) :
    Ready top m cs (i+1) ys j src bs := by
  induction a with
  | nil => exact .nil _
  | cons f _ ih => exact .cons (f.step (by omega) (by omega)) (ih (by omega))

theorem Ready.before (a : Ready top m cs i (spin c n++ys) j src bs) (e : j+src.length≤c) :
    Ready top m cs (i+n) ys j src bs := by
  induction a with
  | nil => exact .nil _
  | cons f _ ih =>
    rw [List.length_cons] at e
    exact .cons (f.before (by omega)) (ih (by omega))

-- top 精确按物理从左至右的零起下标给出。
def TopOrder (top : Ribbon.Port C → Nat) (src : List (Ribbon.Port C)) :=
  ∀ l z r, src=l++z::r → top z=l.length
-- bottom 从右至左读，因此到表尾的项数就是物理列号。
def BottomOrder (bottom : Ribbon.Port C → Nat) (dst : List (Ribbon.Port C)) :=
  ∀ l z r, dst=l++z::r → bottom z=r.length

theorem BottomOrder.head (h : BottomOrder bottom (z::r)) : bottom z=r.length :=
  h [] z r rfl
theorem BottomOrder.tail (h : BottomOrder bottom (z::r)) : BottomOrder bottom r := by
  intro l x t e
  exact h (z::l) x t (by rw [List.cons_append,← e])

theorem initial (t : TopOrder top src) (cs : List Nat) :
    Ready top src.length cs 0 cs 0 src (src.map straight) := by
  have walk : ∀ l r, src=l++r →
      Ready top src.length cs 0 cs l.length r (r.map straight) := by
    intro l r
    induction r generalizing l with
    | nil => exact fun _ => Ready.nil _
    | cons z r ih =>
      intro e
      apply Ready.cons
      · have ht := t l z r e
        refine ⟨?_,?_,True.intro⟩
        · change top z<src.length
          rw [ht,e,List.length_append,List.length_cons]; omega
        simp [station,ht,target]
      have q := ih (l++[z]) (by simp [List.append_assoc,e])
      simpa using q
  exact walk [] _ rfl

end Weave
#print axioms Weave.initial
#print axioms Weave.Ready.before
#print axioms Weave.Ready.beyond
