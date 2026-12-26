-- SPDX-License-Identifier: MIT
-- 抽象调用网络的真实端口与逐条导线语义。none 作外部入口和出口。
import Init
namespace MDFlow

inductive Port (T C : Type) where
  | tap (t : T) (b : Bool)
  | back (t : T)
  | clock (c : C) (b : Bool)
  deriving DecidableEq, Repr

open Port
variable {T C : Type}

-- 从输入端口到输出端口。back 在输入侧是 IR，在输出侧是 OC。
def out (ρ : T → Bool) : Port T C → Port T C
  | tap t i => if ρ t=i then back t else tap t i
  | back t => tap t (ρ t)
  | clock c i => clock c i

theorem out_twice (ρ : T → Bool) (p : Port T C) : out ρ (out ρ p)=p := by
  cases p with
  | tap t b =>
    by_cases e : ρ t=b
    · simp [out,e]
    · simp [out,e]
  | back t => simp [out]
  | clock c b => rfl

theorem out_inj (ρ : T → Bool) {p q : Port T C} (e : out ρ p=out ρ q) : p=q := by
  rw [←out_twice ρ p,e,out_twice]

-- 轨迹从入口逐线行进，每项写到达的输入端口。最后一条线必须通往出口。
abbrev Wire (T C : Type) := Option (Port T C) → Option (Port T C)
inductive Follows (wire : Wire T C) (ρ : T → Bool) :
    Option (Port T C) → List (Port T C) → Option (Port T C) → Prop where
  | done {p} : Follows wire ρ p [] p
  | step {p i xs q} (entry : wire p=some i)
      (tail : Follows wire ρ (some (out ρ i)) xs q) : Follows wire ρ p (i::xs) q

def Route (wire : Wire T C) (ρ : T → Bool) (xs : List (Port T C)) : Prop :=
  ∃ q, Follows wire ρ none xs q ∧ wire q=none

theorem Follows.cat {wire : Wire T C} {ρ : T → Bool} {a b : List (Port T C)} {p q r}
    (h : Follows wire ρ p a q) (g : Follows wire ρ q b r) : Follows wire ρ p (a++b) r := by
  induction h with
  | done => exact g
  | step e _ ih => exact .step e (ih g)

theorem Follows.unique {wire : Wire T C} {ρ : T → Bool} {a b : List (Port T C)} {p q r}
    (h : Follows wire ρ p a q) (g : Follows wire ρ p b r)
    (hstop : wire q=none) (gstop : wire r=none) : a=b := by
  induction h generalizing b r with
  | done =>
    cases g with
    | done => rfl
    | step e _ => rw [hstop] at e; contradiction
  | step e _ ih =>
    cases g with
    | done => rw [gstop] at e; contradiction
    | step f rest =>
      have k := Option.some.inj (e.symm.trans f)
      subst_vars
      exact congrArg (List.cons _) (ih rest hstop gstop)

theorem Route.unique {wire : Wire T C} {ρ : T → Bool} {a b : List (Port T C)}
    (h : Route wire ρ a) (g : Route wire ρ b) : a=b := by
  obtain ⟨q,s,t⟩ := h
  obtain ⟨r,x,y⟩ := g
  exact s.unique x t y

end MDFlow
