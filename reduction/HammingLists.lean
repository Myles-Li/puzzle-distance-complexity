-- SPDX-License-Identifier: MIT
import HammingDecision

/-! 四格桥的两种候选同时受全异约束。只输入两个端盘的逐格并集，不给补全者额外约束。 -/
namespace PuzzleLogic
open SwitchCost
variable {V P W : Type} {s m : Nat}

/-- 输入的完整盘必须是双射。 -/
def Perm (b : V → V) : Prop :=
  (∀ i j, b i=b j → i=j) ∧ ∀ v, ∃ i, b i=v

def Filled (p q b : V → V) : Prop :=
  Perm b ∧ ∀ i, b i=p i ∨ b i=q i

/-- 只用两个直接可构造的端盘指定逐格列表。 -/
def candidates (b : Bits (s+m) → V → V) (suffix : Bits m) : (V → V) → Prop :=
  Filled (b (cat (zeros s) suffix)) (b (cat (ones s) suffix))

/-- 原地标签 a,b,c,d。上游给真实位置，此处没有假定补全只有两种。 -/
structure Gates (b : Bits s → V → V) where
  A : Fin s → V
  B : Fin s → V
  C : Fin s → V
  D : Fin s → V
  diff : ∀ i, A i ≠ D i
  ab : ∀ i, A i ≠ B i
  bc : ∀ i, B i ≠ C i
  ac : ∀ i, A i ≠ C i
  a : ∀ z i, b z (A i) = if z i then D i else A i
  b' : ∀ z i, b z (B i) = if z i then A i else C i
  c : ∀ z i, b z (C i) = if z i then C i else D i
  d : ∀ z i, b z (D i) = B i
  static : ∀ p, (∀ i, p ≠ A i ∧ p ≠ B i ∧ p ≠ C i) → ∀ z w, b z p=b w p

/-- 统一用来表达实际补全集合，不重复标号。 -/
structure Cube (b : Bits s → P) (C : P → Prop) : Prop where
  one : ∀ x y, b x=b y → x=y
  ok : ∀ x, C (b x)
  onto : ∀ p, C p → ∃ x, b x=p

variable {b : Bits s → V → V}

theorem Gates.one (g : Gates b) (x y : Bits s) (eq : b x=b y) : x=y := by
  funext i
  have t := congrFun eq (g.A i)
  rw [g.a,g.a] at t
  cases u : x i <;> cases v : y i <;> simp [u,v,g.diff i,Ne.symm (g.diff i)] at t ⊢

theorem Gates.change (g : Gates b) {x y z : Bits s}
    (bitwise : ∀ i, z i=x i ∨ z i=y i) (p : V) :
    b z p=b x p ∨ b z p=b y p := by
  by_cases movable : ∃ i, p=g.A i ∨ p=g.B i ∨ p=g.C i
  · obtain ⟨i,h⟩ := movable
    rcases h with rfl | rfl | rfl <;> rcases bitwise i with eq | eq <;>
      simp [g.a,g.b',g.c,eq]
  have outside (i : Fin s) : p≠g.A i ∧ p≠g.B i ∧ p≠g.C i :=
    ⟨fun h => movable ⟨i,.inl h⟩,fun h => movable ⟨i,.inr (.inl h)⟩,
      fun h => movable ⟨i,.inr (.inr h)⟩⟩
  exact Or.inl (g.static p outside z x)

/-- 每个有效补全在三格上只能是 (a,c,d) 或 (d,a,c)。 -/
theorem Gates.only (g : Gates b) {x y : Bits s} {p : V → V}
    (ok : Filled (b x) (b y) p) (i : Fin s) :
    (p (g.A i)=g.A i ∧ p (g.B i)=g.C i ∧ p (g.C i)=g.D i) ∨
    (p (g.A i)=g.D i ∧ p (g.B i)=g.A i ∧ p (g.C i)=g.C i) := by
  have a : p (g.A i)=g.A i ∨ p (g.A i)=g.D i := by
    have h := ok.2 (g.A i)
    rw [g.a,g.a] at h
    cases u : x i <;> cases v : y i <;> simp [u,v] at h <;>
      first | exact h | exact Or.symm h | exact Or.inl h | exact Or.inr h
  have j : p (g.B i)=g.C i ∨ p (g.B i)=g.A i := by
    have h := ok.2 (g.B i)
    rw [g.b',g.b'] at h
    cases u : x i <;> cases v : y i <;> simp [u,v] at h <;>
      first | exact h | exact Or.symm h | exact Or.inl h | exact Or.inr h
  have k : p (g.C i)=g.D i ∨ p (g.C i)=g.C i := by
    have h := ok.2 (g.C i)
    rw [g.c,g.c] at h
    cases u : x i <;> cases v : y i <;> simp [u,v] at h <;>
      first | exact h | exact Or.symm h | exact Or.inl h | exact Or.inr h
  rcases a with t | t
  · have u := j.resolve_right (fun eq => g.ab i (ok.1.1 _ _ (t.trans eq.symm)))
    exact Or.inl ⟨t,u,k.resolve_right (fun eq => g.bc i (ok.1.1 _ _ (u.trans eq.symm)))⟩
  have u := k.resolve_left (fun eq => g.ac i (ok.1.1 _ _ (t.trans eq.symm)))
  exact Or.inr ⟨t,j.resolve_left (fun eq => g.bc i (ok.1.1 _ _ (eq.trans u.symm))),u⟩

variable [DecidableEq V]

def Gates.inspect (g : Gates b) (p : V → V) : Bits s :=
  fun i => decide (p (g.A i)=g.D i)

@[simp] theorem Gates.recover (g : Gates b) (x : Bits s) :
    g.inspect (b x)=x := by
  funext i
  cases e : x i <;> simp [Gates.inspect,g.a,e,g.diff i]

theorem Gates.rebuild (g : Gates b) {x y : Bits s} {p : V → V}
    (ok : Filled (b x) (b y) p) : b (g.inspect p)=p := by
  funext v
  by_cases movable : ∃ i, v=g.A i ∨ v=g.B i ∨ v=g.C i
  · obtain ⟨i,h⟩ := movable
    rcases g.only ok i with ⟨a,j,k⟩ | ⟨a,j,k⟩ <;>
      rcases h with rfl | rfl | rfl <;>
        simp [g.a,g.b',g.c,Gates.inspect,a,j,k,g.diff i]
  have outside (i : Fin s) : v≠g.A i ∧ v≠g.B i ∧ v≠g.C i :=
    ⟨fun h => movable ⟨i,.inl h⟩,fun h => movable ⟨i,.inr (.inl h)⟩,
      fun h => movable ⟨i,.inr (.inr h)⟩⟩
  rcases ok.2 v with h | h
  · exact (g.static v outside _ x).trans h.symm
  exact (g.static v outside _ y).trans h.symm

theorem Gates.cube {d : Bits (s+m) → V → V} (g : Gates d) (suffix : Bits m)
    (valid : ∀ x, Perm (d (cat x suffix))) :
    Cube (fun x : Bits s => d (cat x suffix)) (candidates d suffix) := by
  refine ⟨?_,?_,?_⟩
  · intro x y h
    have e := congrArg (headPart s m) (g.one (cat x suffix) (cat y suffix) h)
    simpa using e
  · intro x
    refine ⟨valid x,g.change ?_⟩
    intro i
    rcases parts s m i with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · cases e : x j <;> simp [zeros,ones,e]
    simp
  · intro p h
    have eq := g.rebuild h
    have fix : tailPart s m (g.inspect p)=suffix := by
      funext j
      have a := h.2 (g.A (rightIdx s j))
      simp only [g.a,catR,or_self] at a
      cases e : suffix j <;> simp [tailPart,Gates.inspect,a,e,g.diff (rightIdx s j)]
    refine ⟨headPart s m (g.inspect p),?_⟩
    rw [←fix,cat_both]
    exact eq

#print axioms Gates.only
#print axioms Gates.recover
#print axioms Gates.cube
end PuzzleLogic
