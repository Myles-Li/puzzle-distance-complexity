-- SPDX-License-Identifier: MIT
import GridMiddleFour

/-!
共同的三格编辑图。顶点是满足预算的实际补全，边要求恰好三格内容不同。
零长轨迹要求盘内逐格相同，允许形式化中的盘外占位值不同。
图本身不依赖编码。图的证明才用到中心码和收费性质。
-/
namespace Grid.Duo.Middle.Edition
open Physical PuzzleLogic SwitchCost

structure Graph (B : Type) where
  ok : B → Prop
  differs : B → B → Nat → Prop

variable {B : Type} {q d k : Nat} {hd : 1≤d} {G : Graph B}
variable {A C D : B} {u v w : Code q d}

inductive Walk (G : Graph B) : B → B → Nat → Prop
  | zero {A C} (a : G.ok A) (c : G.ok C) (same : G.differs A C 0) : Walk G A C 0
  | step {A C D k} (old : Walk G A C k) (edge : G.differs C D 3)
      (ok : G.ok D) : Walk G A D (k+1)

def Shortest (G : Graph B) (A C : B) (k : Nat) :=
  Walk G A C k ∧ ∀ j, Walk G A C j → k≤j

structure Chart (G : Graph B) (q : Nat) (hd : 1≤d) where
  shows : Code q d → B → Prop
  exists_at : ∀ u, ∃ A, shows u A
  covers : ∀ A, G.ok A → ∃ u, shows u A
  metric : ∀ {u v A C}, shows u A → shows v C → ∀ t,
    G.differs A C t ↔ t=3*distance u v
  free : ∀ {u A}, shows u A → ¬Matched hd u → G.ok A

theorem Walk.end_ok (p : Walk G A C k) : G.ok C := by
  cases p with
  | zero _ c _ => exact c
  | step _ _ c => exact c

variable (T : Chart G q hd)

theorem bounds (p : Walk G A C k) :
    ∀ {u v}, T.shows u A → T.shows v C →
      distance u v≤k ∧ distance u v%2=k%2 := by
  induction p with
  | zero _ _ same =>
    intro u v a c
    have z := (T.metric a c _).mp same
    omega
  | @step C D k old edge _ ih =>
    intro u v a c
    obtain ⟨w,b⟩ := T.covers C old.end_ok
    have prev := ih a b
    have near := (T.metric b c _).mp edge
    have tri := Valley.triangle u w v
    obtain ⟨_,eq⟩ := even_triangle u w v
    rw [Valley.commute v u] at eq
    omega

theorem start_on (a : T.shows u A) (low : G.ok A) : Walk G A A 0 :=
  .zero low low ((T.metric a a _).mpr (by rw [ham_refl,Nat.mul_zero]))

theorem next_on (p : Walk G A C k) (b : T.shows v C) (c : T.shows w D)
    (edge : distance v w=1) (low : G.ok D) : Walk G A D (k+1) :=
  .step p ((T.metric b c _).mpr (by rw [edge])) low

theorem via (a : T.shows u A) (c : T.shows v C)
    (la : G.ok A) (lc : G.ok C) (e : distance u w=1) (f : distance w v=1)
    (b : T.shows w D) (ld : G.ok D) : Walk G A C 2 :=
  next_on T (next_on T (start_on T a la) a b e ld) b c f lc

theorem has_middle (a : T.shows u A) (c : T.shows v C) (dist : distance u v=2)
    (p : Walk G A C 2) : ∃ w D, distance u w=1 ∧ distance w v=1 ∧ T.shows w D ∧ G.ok D := by
  cases p with
  | step old edge _ =>
    obtain ⟨w,b⟩ := T.covers _ old.end_ok
    have hi : distance u w≤1 := (bounds T old a b).1
    have near := (T.metric b c _).mp edge
    have tri := Valley.triangle u w v
    exact ⟨w,_,by omega,by omega,b,old.end_ok⟩

-- 用恒假命题将既证的“避开所有较贵点”特化为避开所有中心码字。
def reject (q : Nat) : Statement q (Fin 0) := .lit false

theorem excluded (u : Code q d) : Failed (reject q) hd u ↔ Matched hd u := by
  refine ⟨And.left,fun t => ⟨t,?_⟩⟩
  rintro ⟨_,bad⟩
  cases bad

theorem spare_vertex (out : ¬Failed (reject q) hd u) : ∃ A, T.shows u A ∧ G.ok A := by
  obtain ⟨A,s⟩ := T.exists_at u
  exact ⟨A,s,T.free s (fun e => out ((excluded _).mpr e))⟩

#print axioms bounds
#print axioms has_middle
#print axioms spare_vertex

end Grid.Duo.Middle.Edition
