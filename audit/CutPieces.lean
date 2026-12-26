-- SPDX-License-Identifier: MIT
-- 给每个高位背景一个编号。相同编号的两个互斥区间必完整处于同一凸段或凹段。
import CutPigeon
set_option maxHeartbeats 1400000
namespace LiteralLength.Query
variable {X : Query} {q r p t m i j b : Nat} {v w : List Nat}

def lo (X : Query) (r : Nat) (w : List Nat) := X.side w+lowEnd X.F X.s r
def hi (X : Query) (r : Nat) (w : List Nat) := X.side w+highEnd X.F X.s r

theorem ends (X : Query) (r : Nat) (w : List Nat) : X.lo r w≤X.hi r w := by
  have h := start X.F X.s r
  unfold Within at h
  unfold lo hi;omega

structure Pieces (X : Query) (q b : Nat) where
  tag : Int → Nat
  mono : ∀ x y, x≤y → tag x≤tag y
  limit : ∀ x, X.N+lowEnd X.F X.s q≤x → x≤X.N+highEnd X.F X.s q → tag x<b
  shape : ∀ x y, X.N+lowEnd X.F X.s q≤x → x≤y → y≤X.N+highEnd X.F X.s q →
    tag x=tag y → Shape X.D x y

def Pieces.code (P : Pieces X q b) (r : Nat) (w : List Nat) :=
  label (P.tag (X.lo r w)) (P.tag (X.hi r w))

def Enclosed (X : Query) (q r : Nat) (w : List Nat) :=
  X.N+lowEnd X.F X.s q≤X.lo r w ∧ X.hi r w≤X.N+highEnd X.F X.s q

theorem closed (X : Query) (r : Nat) (h : i<choose p t) :
    X.Enclosed (r+p) r (select r p t i) := by
  have l := inside X.F X.s r h _ (left_end X.F X.s r)
  have u := inside X.F X.s r h _ (right_end X.F X.s r)
  unfold Within at l u
  unfold Enclosed lo hi side
  omega

theorem Pieces.bound (P : Pieces X q b) (h : X.Enclosed q r w) :
    P.code r w<2*b-1 := by
  have a := X.ends r w
  unfold Enclosed at h
  exact label_valid (P.mono _ _ a) (P.limit _ (by omega) h.2)

theorem Pieces.collision (P : Pieces X q b) (cross : X.Cross (t+1)) (nz : X.b≠0)
    (ord : Ordered X.F X.s r) (hr : 2≤r) (fit : r≤X.m)
    (sv : Group r X.m t v) (sw : Group r X.m t w)
    (hv : X.Enclosed q r v) (hw : X.Enclosed q r w)
    (sep : X.hi r v<X.lo r w) (key : P.code r v=P.code r w) :
    (r-5)*(r-4)≤64*(X.s+X.u) := by
  have p := X.ends r v
  have h := X.ends r w
  have l := label_match (P.mono _ _ p) (P.mono _ _ (Int.le_of_lt sep)) (P.mono _ _ h) key
  have z := P.shape _ _ hv.1 (by omega) hw.2 l
  exact two_profiles z (capture cross fit sv (Int.le_refl _) (Int.le_refl _))
    (capture cross fit sw (by exact sep) (Int.le_refl _)) ord nz hr

end LiteralLength.Query
#print axioms LiteralLength.Query.Pieces.collision
namespace LiteralLength.Query
variable {X : Query} {r p t i j b : Nat}

theorem Group.widen {q r m t : Nat} {w : List Nat} (sel : Group r q t w)
    (bound : q≤m) : Group r m t w :=
  ⟨sel.1,sel.2.1,fun i h => ⟨(sel.2.2 i h).1,Nat.lt_of_lt_of_le (sel.2.2 i h).2 bound⟩⟩

theorem Pieces.cut (P : Pieces X (r+p) b) (cross : X.Cross (t+1)) (nz : X.b≠0)
    (ord : Ordered X.F X.s (r+p)) (fit : r+p≤X.m) (hr : 2≤r) :
    choose p t<2*b ∨ (r-5)*(r-4)≤64*(X.s+X.u) := by
  by_cases cheap : (r-5)*(r-4)≤64*(X.s+X.u)
  · exact .inr cheap
  have sort : Ordered X.F X.s r :=
    ⟨fun i hi => ord.1 i (by omega),fun i j less bound => ord.2 i j less (by omega)⟩
  have rel (i j : Nat) (hi : i<choose p t) (hj : j<choose p t) (lt : i<j)
      (eq : P.code r (select r p t i)=P.code r (select r p t j)) : False := by
    have sep := (disjoint ord (Nat.le_refl _) hi hj lt).translate X.N
    have vi := Group.widen (unrank r hi) fit
    have vj := Group.widen (unrank r hj) fit
    have ci := closed X r hi
    have cj := closed X r hj
    rcases sep with less|more
    · exact cheap (P.collision cross nz sort hr (by omega) vi vj ci cj less eq)
    exact cheap (P.collision cross nz sort hr (by omega) vj vi cj ci more eq.symm)
  have inj : Injective (choose p t) (fun i => P.code r (select r p t i)) := by
    intro i j hi hj eq
    by_cases lt : i<j
    · exact False.elim (rel i j hi hj lt eq)
    by_cases gt : j<i
    · exact False.elim (rel j i hj hi gt eq.symm)
    omega
  have cnt := pigeon inj (fun i hi => P.bound (closed X r hi))
  have h := start X.F X.s (r+p)
  unfold Within at h
  have e := P.limit X.N (by omega) (by omega)
  exact .inl (by omega)
end LiteralLength.Query
#print axioms LiteralLength.Query.Pieces.cut
