-- SPDX-License-Identifier: MIT
-- 同时重命名边长字段和预算字段，转移原问题的阈值比较和分段条件。
import CutBounds
set_option maxHeartbeats 1500000
namespace LiteralLength
variable {F : Field} {f : Nat → Nat} {i s m t q b : Nat}

theorem count_live (p : 0<leading F i s) : 1≤count F i s := by
  unfold count
  induction s with
  | zero => exact False.elim (Nat.not_lt_zero _ p)
  | succ s ih =>
    rw [leading] at p
    rw [sum]
    by_cases a : useBit (F s) i=1
    · omega
    rw [if_neg a] at p
    have := ih p
    omega

theorem active_s (F : Field) (s m : Nat) : activeCount F s m≤s := by
  apply Nat.le_trans _ (width F s m)
  apply sum_le
  intro i _
  by_cases e : leading F i s=0
  · simp [key,e,show ¬s+i+1≤s by omega]
  have p := count_live (show 0<leading F i s by omega)
  unfold key
  split <;>split <;>omega

namespace Query
variable {X : Query} {w : List Nat}

noncomputable def reorder (X : Query) (f : Nat → Nat) : Query :=
  {X with F:=pull X.m f X.F,G:=pull X.m f X.G}

theorem arranged (h : IndexOrder X.F X.s X.m f) :
    Arranged (X.reorder f) (activeCount X.F X.s X.m) :=
  ⟨active_bound _ _ _,h.sorted,fun _ lo hi => h.silent lo hi⟩

theorem agree (h : IndexOrder X.F X.s X.m f) (sel : Group 0 X.m t w) :
    (X.reorder f).test w=X.test (w.map f) := by
  have ran (i : Nat) (p : i∈w) := (sel.2.2 i p).2
  simp only [test,side,budget,reorder,value_map _ _ h.inj ran]

theorem Cross.rename (cross : X.Cross t) (h : IndexOrder X.F X.s X.m f) :
    (X.reorder f).Cross t := by
  intro v w hv hw
  rw [agree h hv,agree h hw]
  exact cross _ _ (rename_group h.inj h.valid hv) (rename_group h.inj h.valid hw)

def Pieces.rename (P : Pieces X X.m b) (h : IndexOrder X.F X.s X.m f) (bound : q≤X.m) :
    Pieces (X.reorder f) q b where
  tag := P.tag
  mono := P.mono
  limit := by
    intro x lo hi
    have e := shrink h bound
    dsimp only [reorder] at lo hi
    exact P.limit x (by omega) (by omega)
  shape := by
    intro x y lo le hi eq
    have e := shrink h bound
    dsimp only [reorder] at lo hi
    exact P.shape _ _ (by omega) le (by omega) eq

end Query
end LiteralLength
#print axioms LiteralLength.active_s
#print axioms LiteralLength.Query.Cross.rename
namespace LiteralLength.Query
variable {X : Query} {b t : Nat}

def active (X : Query) := activeCount X.F X.s X.m

theorem trade (cross : X.Cross t) (pos : 1≤t) (room : t+2≤X.m) (nz : X.b≠0)
    (P : Pieces X X.m b) :
    X.m≤X.active+2 ∧ X.active≤X.s ∧ ∀ r, 2≤r → r≤X.active →
    choose (X.active-r) (t-1)<2*b ∨ (r-5)*(r-4)≤64*(X.s+X.u) := by
  obtain ⟨f,h⟩ := sorting X.F X.s X.m
  have g := arranged h
  have c := cross.rename h
  rw [show t=t-1+1 by omega] at c
  have bound : X.active≤X.m := active_bound _ _ _
  refine ⟨g.few c (by dsimp only [reorder];omega),active_s _ _ _,?_⟩
  intro r hr fit
  have eq : r+(X.active-r)=X.active := by omega
  have cut := P.rename h (by omega : r+(X.active-r)≤X.m)
  apply cut.cut c nz _ (by dsimp only [reorder];omega) hr
  rw [eq]
  exact g.active

end LiteralLength.Query
#print axioms LiteralLength.Query.trade
