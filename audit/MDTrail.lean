-- SPDX-License-Identifier: MIT
-- 走法显式保存逐步有向边，最新一步在表头。上升数直接统计，不由终点键值定义。
import Verify
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
namespace OptimalSearch.MD
variable {X : Type} {E : X → X → Prop} {s t x y : X} {next : X → List X}
  {h : X → Nat} {D C T k d n r g : Nat}

inductive Trail (E : X → X → Prop) (s : X) : Nat → X → List (X × X) → Prop where
  | root : Trail E s 0 s []
  | step {k x y es} (p : Trail E s k x es) (e : E x y) :
      Trail E s (k+1) y ((x,y)::es)

def rises (h : X → Nat) : List (X × X) → Nat
  | [] => 0
  | (x,y)::es => rises h es + if h x<h y then 1 else 0

def UnitStep (E : X → X → Prop) (h : X → Nat) :=
  ∀ ⦃x y⦄, E x y → h x=h y+1 ∨ h y=h x+1

def Budget (E : X → X → Prop) (h : X → Nat) (s : X) (r : Nat) (x : X) :=
  ∃ k es, Trail E s k x es ∧ rises h es<r

variable {es : List (X × X)}

theorem Trail.walk (p : Trail E s k x es) : Walk E s k x := by
  induction p with
  | root => exact .root
  | step _ e ih => exact .snoc ih e

theorem trail (p : Walk E s k x) : ∃ es, Trail E s k x es := by
  induction p with
  | root => exact ⟨_,.root⟩
  | snoc _ e ih =>
    obtain ⟨es,a⟩ := ih
    exact ⟨_,.step a e⟩

theorem Trail.balance (step : UnitStep E h) (p : Trail E s k x es) :
    k+h x=h s+2*rises h es := by
  induction p with
  | root => simp [rises]
  | step _ edge ih =>
    have := step edge
    rw [rises]
    split <;> omega

theorem parity (step : UnitStep E h) (zero : h t=0) (w : Walk E s D t) :
    ∃ r, D=h s+2*r := by
  obtain ⟨es,p⟩ := trail w
  have := p.balance step
  exact ⟨rises h es,by omega⟩

theorem strict_of_cost (step : UnitStep E h) (w : Walk E s k x) (small : k+h x<D) :
    Strict E h 1 D s k x := by
  induction w with
  | root => exact .root (by omega)
  | snoc _ e ih =>
    have := step e
    exact .snoc (ih (by omega)) e (by omega)

theorem budget_iff (step : UnitStep E h) (cost : D=h s+2*r) :
    Budget E h s r x ↔ ∃ k, Strict E h 1 D s k x := by
  constructor
  · rintro ⟨k,es,p,low⟩
    have := p.balance step
    exact ⟨k,strict_of_cost step p.walk (by omega)⟩
  rintro ⟨k,p⟩
  obtain ⟨es,w⟩ := trail p.walk
  have := w.balance step
  have := p.last
  exact ⟨k,es,w,by omega⟩

def Descend (E : X → X → Prop) (h : X → Nat) (x y : X) :=
  E x y ∧ h x=h y+1

theorem Budget.one (step : UnitStep E h) :
    Budget E h s 1 x ↔ ∃ k, Walk (Descend E h) s k x := by
  constructor
  · rintro ⟨k,es,p,low⟩
    refine ⟨k,?_⟩
    induction p with
    | root => exact .root
    | step _ e ih =>
      have := step e
      rw [rises] at low
      exact .snoc (ih (by split at low <;> omega)) ⟨e,by split at low <;> omega⟩
  rintro ⟨k,p⟩
  induction p with
  | root => exact ⟨0,[],.root,by simp [rises]⟩
  | snoc _ e ih =>
    obtain ⟨j,es,w,low⟩ := ih
    refine ⟨j+1,_,.step w e.1,?_⟩
    have := e.2
    rw [rises]
    split <;> omega

theorem descent_acyclic (p : Walk (Descend E h) x k y) :
    k+h y=h x := by
  induction p with
  | root => omega
  | snoc _ e ih => have := e.2; omega

def Logs (P : X → Prop) (xs : List X) := ∀ x, x∈xs ↔ P x

end OptimalSearch.MD
#print axioms OptimalSearch.MD.budget_iff
#print axioms OptimalSearch.MD.Budget.one
