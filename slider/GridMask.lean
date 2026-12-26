-- SPDX-License-Identifier: MIT
import HammingCounting

/-!
两张完整表的每个补全都要满足标签全异。
先证明由同一标签在两表中的出现位置得到的联动条件，
再证明沿联动类拼接任意两个补全，仍得到一个补全。
-/
namespace Grid.Space
open PuzzleLogic SwitchCost
variable {V : Type} {P Q A B : V → V} {i x y : V}

def Locked (P Q : V → V) (x y : V) :=
  ∀ A, Filled P Q A → (A x=P x ↔ A y=P y)

theorem Locked.self (P Q : V → V) (x : V) : Locked P Q x x :=
  fun _ _ => Iff.rfl

theorem Locked.symm (h : Locked P Q x y) : Locked P Q y x :=
  fun A a => (h A a).symm

theorem beside (p : Perm P) (q : Perm Q) (atSite : P x=Q y) : Locked P Q x y := by
  by_cases e : x=y
  · subst y
    exact Locked.self _ _ _
  intro C c
  constructor
  · intro first
    rcases c.2 y with here | alt
    · exact here
    exact False.elim (e (c.1.1 x y (first.trans (atSite.trans alt.symm))))
  intro second
  obtain ⟨k,h⟩ := c.1.2 (P x)
  rcases c.2 k with here | alt
  · have eq := p.1 k x (here.symm.trans h)
    subst k
    exact h
  have eq := q.1 k y (alt.symm.trans (h.trans atSite))
  subst k
  exact False.elim (e (p.1 x y (h.symm.trans second)))

theorem same (p : Perm P) (q : Perm Q) (a : Filled P Q A) (b : Filled P Q B)
    (shared : A x=B y) : Locked P Q x y := by
  rcases a.2 x with l | l <;> rcases b.2 y with r | r
  · rw [p.1 _ _ (l.symm.trans (shared.trans r))]
    exact Locked.self _ _ _
  · exact beside p q (l.symm.trans (shared.trans r))
  · exact (beside p q (r.symm.trans (shared.symm.trans l))).symm
  rw [q.1 _ _ (l.symm.trans (shared.trans r))]
  exact Locked.self _ _ _

theorem aligned (d : Locked P Q x y) : Locked P Q i x ↔ Locked P Q i y :=
  ⟨fun h C c => (h C c).trans (d C c),
   fun h C c => (h C c).trans (d C c).symm⟩

noncomputable def mix (P Q : V → V) (i : V) (A B : V → V) (x : V) : V :=
  @ite V (Locked P Q i x) (Classical.propDecidable _) (A x) (B x)

theorem hit (h : Locked P Q i x) : mix P Q i A B x=A x := by
  unfold mix
  exact if_pos h

theorem miss (h : ¬Locked P Q i x) : mix P Q i A B x=B x := by
  unfold mix
  exact if_neg h

theorem joined (p : Perm P) (q : Perm Q) (a : Filled P Q A) (b : Filled P Q B)
    (i : V) : Filled P Q (mix P Q i A B) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x y e
    by_cases hx : Locked P Q i x
    · rw [hit hx] at e
      by_cases hy : Locked P Q i y
      · rw [hit hy] at e
        exact a.1.1 x y e
      rw [miss hy] at e
      exact False.elim (hy ((aligned (same p q a b e)).mp hx))
    rw [miss hx] at e
    by_cases hy : Locked P Q i y
    · rw [hit hy] at e
      exact False.elim (hx ((aligned (same p q b a e)).mpr hy))
    rw [miss hy] at e
    exact b.1.1 x y e
  · intro v
    obtain ⟨x,h⟩ := a.1.2 v
    obtain ⟨y,w⟩ := b.1.2 v
    by_cases hx : Locked P Q i x
    · exact ⟨x,(hit hx).trans h⟩
    have hy : ¬ Locked P Q i y := fun e => hx
      ((aligned (same p q a b (h.trans w.symm))).mpr e)
    exact ⟨y,(miss hy).trans w⟩
  intro x
  by_cases hx : Locked P Q i x
  · rw [hit hx]
    exact a.2 x
  rw [miss hx]
  exact b.2 x

#print axioms beside
#print axioms same
#print axioms joined


theorem lhs (p : Perm P) (Q : V → V) : Filled P Q P :=
  ⟨p,fun _ => .inl rfl⟩

theorem rhs (P : V → V) (q : Perm Q) : Filled P Q Q :=
  ⟨q,fun _ => .inr rfl⟩

/-- 让右表在 i 所在的联动类上改用左表标签，余下各处不变。 -/
noncomputable def fixed (P Q : V → V) (i : V) := mix P Q i P Q

theorem fixed_ok (p : Perm P) (q : Perm Q) (i : V) : Filled P Q (fixed P Q i) :=
  joined p q (lhs p Q) (rhs P q) i

theorem low (h : Filled P (fixed P Q i) A) (e : Locked P Q i x) : A x=P x := by
  rcases h.2 x with k | k
  · exact k
  exact k.trans (hit e)

theorem included (p : Perm P) (q : Perm Q) (h : Filled P (fixed P Q i) A) :
    Filled P Q A := by
  refine ⟨h.1,?_⟩
  intro x
  rcases h.2 x with k | k
  · exact .inl k
  rw [k]
  exact (fixed_ok p q i).2 x

theorem reduced (p : Perm P) (q : Perm Q) (a : Filled P Q A) (i : V) :
    Filled P (fixed P Q i) (mix P Q i P A) := by
  refine ⟨(joined p q (lhs p Q) a i).1,?_⟩
  intro x
  by_cases k : Locked P Q i x
  · exact .inl (hit k)
  rw [miss k,fixed,miss k]
  exact a.2 x

noncomputable def choose (P Q : V → V) (i : V) (b : Bool) (A : V → V) :=
  mix P Q i (if b then Q else P) A

theorem choose_here (P Q : V → V) (i : V) (b : Bool) (A : V → V) :
    choose P Q i b A i=(if b then Q else P) i :=
  hit (Locked.self P Q i)

theorem choose_inj {b c : Bool} (d : P i≠Q i)
    (a : Filled P (fixed P Q i) A) (w : Filled P (fixed P Q i) B)
    (equal : choose P Q i b A=choose P Q i c B) : b=c ∧ A=B := by
  have point := congrFun equal i
  rw [choose_here,choose_here] at point
  constructor
  · cases b <;> cases c <;> simp_all [Ne.symm d]
  funext x
  by_cases h : Locked P Q i x
  · rw [low a h,low w h]
  have e := congrFun equal x
  rw [choose,choose,miss h,miss h] at e
  exact e

theorem choose_back (a : Filled P Q A) (i : V) :
    ∃ b, choose P Q i b (mix P Q i P A)=A := by
  by_cases eq : A i=P i
  · refine ⟨false,?_⟩
    funext x
    by_cases h : Locked P Q i x
    · rw [choose,hit h]
      exact ((h A a).mp eq).symm
    rw [choose,miss h,miss h]
  refine ⟨true,?_⟩
  funext x
  by_cases h : Locked P Q i x
  · rw [choose,hit h]
    exact ((a.2 x).resolve_left (fun g => eq ((h A a).mpr g))).symm
  rw [choose,miss h,miss h]

#print axioms fixed_ok
#print axioms included
#print axioms reduced
#print axioms choose_inj
#print axioms choose_back


variable {m : Nat} {draw : Bits m → V → V}

noncomputable def addBit (P Q : V → V) (i : V) (d : Bits m → V → V)
    (z : Bits (m+1)) := choose P Q i (z 0) (d (fun j => z j.succ))

theorem grow (p : Perm P) (q : Perm Q) (d : P i≠Q i)
    (h : Cube draw (Filled P (fixed P Q i))) :
    Cube (addBit P Q i draw) (Filled P Q) := by
  constructor
  · intro x y equal
    obtain ⟨a,b⟩ := choose_inj d (h.ok _) (h.ok _) equal
    have tail := h.one _ _ b
    funext j
    exact Fin.cases a (fun k => congrFun tail k) j
  · intro x
    have z : Filled P Q (if x 0 then Q else P) := by
      split
      · exact rhs P q
      exact lhs p Q
    exact joined p q z (included p q (h.ok _)) i
  intro A a
  obtain ⟨b,left⟩ := choose_back a i
  obtain ⟨u,right⟩ := h.onto _ (reduced p q a i)
  refine ⟨consBit b u,?_⟩
  have e : (fun j : Fin m => consBit b u j.succ)=u :=
    funext fun j => consBit_tail _ _ j
  rw [addBit,consBit_head,e,right,left]

/-- 左右表相同时恰有一个补全。 -/
theorem singleton (p : Perm P) :
    Cube (fun _ : Bits 0 => P) (Filled P P) := by
  refine ⟨fun _ _ _ => funext (fun i => Fin.elim0 i),fun _ => lhs p P,?_⟩
  intro A a
  exact ⟨zeros 0,funext fun i => ((a.2 i).elim id id).symm⟩

#print axioms grow
#print axioms singleton

end Grid.Space
