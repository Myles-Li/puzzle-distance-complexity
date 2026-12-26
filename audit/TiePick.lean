-- SPDX-License-Identifier: MIT
-- 按最小 f 选取节点。f 相等时，true 偏好更大的 g，false 偏好更小的 g。
import AStar
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace OptimalSearch.AStar.Tie
variable {X I : Type} {E : X → X → Prop} {s t x y : X} {next : X → List X}
  {h : X → Nat} {scale C D k d n : Nat} {st : State X} {u v : Node X}
  {deep : Bool} {q : List (Node X)}

def Before (h : X → Nat) (scale : Nat) (deep : Bool) (u v : Node X) : Prop :=
  score h scale u < score h scale v ∨
    score h scale u = score h scale v ∧ (if deep then v.g≤u.g else u.g≤v.g)

instance decideBefore (h : X → Nat) (scale : Nat) (deep : Bool) (u v : Node X) :
    Decidable (Before h scale deep u v) := by
  unfold Before
  cases deep <;> simp only [Bool.false_eq_true,if_false,if_true] <;> infer_instance

def Best (h : X → Nat) (scale : Nat) (deep : Bool) (q : List (Node X)) (u : Node X) :=
  u∈q ∧ ∀ v, v∈q → Before h scale deep u v

theorem Best.least (b : Best h scale deep q u) : Minimum h scale q u :=
  ⟨b.1,fun v hv => (b.2 v hv).elim Nat.le_of_lt (fun p => Nat.le_of_eq p.1)⟩

theorem Before.refl (h : X → Nat) (scale : Nat) (deep : Bool) (u : Node X) :
    Before h scale deep u u :=
  .inr ⟨rfl,by split <;> exact Nat.le_refl _⟩

theorem Before.trans {w : Node X} (a : Before h scale deep u v)
    (b : Before h scale deep v w) : Before h scale deep u w := by
  cases deep <;> simp only [Before,Bool.false_eq_true,if_false,if_true] at * <;> omega

theorem Before.flip (a : ¬Before h scale deep u v) : Before h scale deep v u := by
  cases deep <;> simp only [Before,Bool.false_eq_true,if_false,if_true] at * <;> omega

def pick (h : X → Nat) (scale : Nat) (deep : Bool) :
    List (Node X) → Option (Node X)
  | [] => none
  | a::q => match pick h scale deep q with
    | none => some a
    | some b => if Before h scale deep a b then some a else some b

theorem choice (h : X → Nat) (scale : Nat) (deep : Bool) (q : List (Node X)) :
    q=[] ∨ ∃ v, pick h scale deep q=some v ∧ Best h scale deep q v := by
  induction q with
  | nil => exact .inl rfl
  | cons u q ih =>
    right
    rcases ih with rfl|⟨v,hv,b⟩
    · refine ⟨u,rfl,by simp,?_⟩
      intro w hw
      simp at hw
      subst w
      exact Before.refl _ _ _ _
    by_cases better : Before h scale deep u v
    · refine ⟨u,by simp [pick,hv,better],by simp,?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl|old
      · exact Before.refl _ _ _ _
      exact better.trans (b.2 w old)
    refine ⟨v,by simp [pick,hv,better],List.mem_cons_of_mem _ b.1,?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl|old
    · exact Before.flip better
    exact b.2 w old

end OptimalSearch.AStar.Tie
#print axioms OptimalSearch.AStar.Tie.choice
