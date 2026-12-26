-- SPDX-License-Identifier: MIT
-- 双端上下界的合流。给定选树取最小值即可造出对应方向的最短解，
-- 反过来由任何最短解必能恢复具有该方向且取最小值的选树。
import DualPlan

namespace Upper.Network.Dual
open Physical TileCharge
variable {d : RootPlan} {n : Nat} {β : Pos n} {B : Board n} {vs : List Nat} {i : Bool}

def Drawn (d : RootPlan) (n : Nat) :=
  ∀ j ws, Junction.Tree d.g (d.remaining j) ws → ∃ a : Dual, a.Static d j ws n

def Complete (d : RootPlan) :=
  ∀ p, d.tube p ≠ none → ∃ m ∈ d.marks, p ∈ m.labels

def Best (d : RootPlan) (i : Bool) (vs : List Nat) :=
  Junction.Tree d.g (d.remaining i) vs ∧
    ∀ j ws, Junction.Tree d.g (d.remaining j) ws → d.cost i vs ≤ d.cost j ws

theorem min_nat (P : Nat → Prop) {k : Nat} (h : P k) :
    ∃ m, P m ∧ ∀ l, P l → m ≤ l := by
  suffices aux : ∀ u, (∃ t, t ≤ u ∧ P t) → ∃ m, P m ∧ ∀ l, P l → m ≤ l from
    aux k ⟨k,Nat.le_refl _,h⟩
  intro u
  induction u with
  | zero =>
    rintro ⟨t,ht,p⟩
    exact ⟨t,p,fun l _ => by omega⟩
  | succ u ih =>
    rintro ⟨t,ht,p⟩
    by_cases smaller : ∃ x, x ≤ u ∧ P x
    · exact ih smaller
    exact ⟨t,p,fun l pl => Classical.byContradiction (fun no => smaller ⟨l,by omega,pl⟩)⟩

theorem best_exists (yes : ∃ j ws, Junction.Tree d.g (d.remaining j) ws) :
    ∃ i vs, Best d i vs := by
  obtain ⟨j,ws,t⟩ := yes
  let P := fun k => ∃ l zs, Junction.Tree d.g (d.remaining l) zs ∧ d.cost l zs = k
  obtain ⟨k,⟨i,vs,tr,eq⟩,least⟩ := min_nat P (k := d.cost j ws) ⟨_,_,t,rfl⟩
  exact ⟨i,vs,tr,fun l zs w => by rw [eq]; exact least _ ⟨l,zs,w,rfl⟩⟩

theorem optimal_run (st : RootStatic d β B) (cover : Complete d)
    (size : flaggedCount d.sw.active d.body ≤ d.M) (draw : Drawn d n)
    (b : Best d i vs) :
    ∃ qs, ShortestClosed β B qs ∧ qs.length = d.cost i vs ∧ BothEnds β qs i := by
  obtain ⟨a,g⟩ := draw _ _ b.1
  obtain ⟨qs,w,len,dir⟩ := exact_route st cover b.1 g
  refine ⟨qs,⟨w,?_⟩,len,dir⟩
  intro alt h
  rw [len]
  by_cases bd : alt.length ≤ d.limit
  · obtain ⟨j,ws,t,_,le,_⟩ := h.root_lower st bd
    exact Nat.le_trans (b.2 _ _ t) le
  · exact Nat.le_trans (st.within size i vs) (by omega)

def First (qs : List (Pos n)) (i : Bool) :=
  ∃ x tail, qs = x :: tail ∧ emb x = sideStep i

theorem both_first {qs : List (Pos n)} (h : BothEnds β qs i) : First qs i := by
  obtain ⟨q,head,_,e,h,_⟩ := h
  exact ⟨q,head,h,e⟩

theorem unique_first {qs : List (Pos n)} {j : Bool} (a : First qs i) (b : First qs j) : i = j := by
  obtain ⟨x,s,rfl,h⟩ := a
  obtain ⟨z,t,eq,k⟩ := b
  have c := (List.cons.inj eq).1
  subst z
  have e := h.symm.trans k
  cases i <;> cases j <;> simp [sideStep,coord] at e ⊢

theorem recover_best (st : RootStatic d β B) (cover : Complete d)
    (size : flaggedCount d.sw.active d.body ≤ d.M) (draw : Drawn d n)
    (yes : ∃ j ws, Junction.Tree d.g (d.remaining j) ws)
    {qs : List (Pos n)} (w : ShortestClosed β B qs) :
    ∃ i vs, Best d i vs ∧ d.cost i vs = qs.length ∧ BothEnds β qs i ∧
      sideStep (!i) ∉ (β::qs).map emb := by
  obtain ⟨i,vs,tr,_,eq,ends,avoid,optimal⟩ := w.direction st size (upper st cover draw) yes
  exact ⟨i,vs,⟨tr,optimal⟩,eq,ends,avoid⟩

theorem first_some (st : RootStatic d β B) (cover : Complete d)
    (size : flaggedCount d.sw.active d.body ≤ d.M) (draw : Drawn d n)
    (yes : ∃ j ws, Junction.Tree d.g (d.remaining j) ws) :
    (∃ qs, ShortestClosed β B qs ∧ First qs i) ↔ ∃ vs, Best d i vs := by
  constructor
  · rintro ⟨qs,w,f⟩
    obtain ⟨j,vs,b,_,both,_⟩ := recover_best st cover size draw yes w
    rw [unique_first f (both_first both)]
    exact ⟨vs,b⟩
  · rintro ⟨vs,b⟩
    obtain ⟨qs,w,_,ends⟩ := optimal_run st cover size draw b
    exact ⟨qs,w,both_first ends⟩

theorem first_all (st : RootStatic d β B) (cover : Complete d)
    (size : flaggedCount d.sw.active d.body ≤ d.M) (draw : Drawn d n)
    (yes : ∃ j ws, Junction.Tree d.g (d.remaining j) ws) :
    (∀ qs, ShortestClosed β B qs → First qs i) ↔
      ∀ j vs, Best d j vs → j = i := by
  constructor
  · intro all j vs b
    obtain ⟨qs,w,_,ends⟩ := optimal_run st cover size draw b
    exact unique_first (both_first ends) (all qs w)
  · intro all qs w
    obtain ⟨j,vs,b,_,both,_⟩ := recover_best st cover size draw yes w
    rw [← all j vs b]
    exact both_first both

-- 偏置一格、参考树无错配。输出一条已知长度、所有真连续子路最优的实解。
theorem reference (st : RootStatic d β B) (cover : Complete d)
    (draw : Drawn d n) (bias : d.bias = 1)
    (tree : Junction.Tree d.g (d.remaining true) vs) (matchup : d.sw.distance vs d.body = 0) :
    ∃ qs, Walk β B β qs id β ∧ qs.length = d.reference ∧ BothEnds β qs true ∧
      ProperGeodesics β B qs ∧
      (ShortestClosed β B qs ↔
        ¬ ∃ ws, Junction.Tree d.g (d.remaining false) ws ∧ d.sw.distance ws d.body = 0) ∧
      ∀ alt, Walk β B β alt id β → alt.length < qs.length →
        alt.length + 2 = qs.length ∧ BothEnds β alt false ∧ sideStep true ∉ (β::alt).map emb := by
  obtain ⟨a,g⟩ := draw _ _ tree
  obtain ⟨qs,w,c,ends⟩ := exact_route st cover tree g
  have len : qs.length = d.reference := by
    rw [c]
    simp [RootPlan.cost,RootPlan.tip,RootPlan.reference,bias,matchup,Nat.add_assoc]
  refine ⟨qs,w,len,ends,ends.reference_proper st bias len,
    w.reference_optimal st bias len (upper st cover draw),?_⟩
  intro alt altW short
  rw [len] at short ⊢
  obtain ⟨eq,e,x,_⟩ := altW.cheaper st bias short
  exact ⟨eq,e,x⟩

#print axioms best_exists
#print axioms optimal_run
#print axioms first_some
#print axioms first_all
#print axioms reference

end Upper.Network.Dual
