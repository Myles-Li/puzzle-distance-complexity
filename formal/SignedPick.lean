-- SPDX-License-Identifier: MIT
-- 分开抽取两类行带，分别累计缺失代价。
import SignedSize
namespace LoopLock.Family.Net
set_option maxHeartbeats 900000
variable {I : Type} {G : Net I} {x y : I → Bool}


structure WideSample (G : Net I) (good : Int → Prop) (c b : List Int) (k : Nat) : Prop where
  free : ∀ r, r∈c → r∈G.wideRows ∧ good r
  charge : ∀ r, r∈b → r∈G.wideRows ∧ ¬good r
  clean : distinct b
  once : distinct (c.map G.wideOwn)
  sum : G.absolute+(k : Int)≤isum G.earn (c.map G.wideOwn)+(b.length : Int)
  many : G.base.length≤c.length+k
  kept : k=0 → ∀ v, v∈G.base → v∈c.map G.wideOwn

theorem wideBefore_pins {v : Int} {u a c b d : List Int} {t : Nat} {good : Int → Prop}
    (p : Picks t G.wideOwn good u a c b d) (m : v∈c.map G.wideOwn) : v∈u :=
  (p.order.members v).mp (mem_cat.mpr (.inl m))

theorem wideAfter_pins {v : Int} {u a c b d : List Int} {t : Nat} {good : Int → Prop}
    (p : Picks t G.wideOwn good u a c b d) (m : v∈b.map G.wideOwn) : v∈u :=
  (p.order.members v).mp (mem_cat.mpr (.inr m))

theorem wideSample (h : G.Sound) (good : Int → Prop) : ∃ c b k, WideSample G good c b k := by
  have d := distinct_cat.mp h.diff
  have e := distinct_cat.mp G.wideMarks_pair
  obtain ⟨c,m,b,p⟩ := chooseRows G.wideMain_bundle (by decide) d.1 e.1 good
  obtain ⟨t,r,z,q⟩ := chooseRows G.widePin_bundle (by decide) d.2.1 e.2.1 good
  refine ⟨c++t,b++z,m.length,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i a
    rw [wideRows_pair,mem_cat]
    rcases mem_cat.mp a with y|y
    · exact ⟨.inl (p.free i y).1,(p.free i y).2⟩
    exact ⟨.inr (q.free i y).1,(q.free i y).2⟩
  · intro i a
    rw [wideRows_pair,mem_cat]
    rcases mem_cat.mp a with y|y
    · exact ⟨.inl (p.charged i y).1,(p.charged i y).2⟩
    exact ⟨.inr (q.charged i y).1,(q.charged i y).2⟩
  · exact distinct_cat.mpr ⟨p.diff,q.diff,
      fun i a f => e.2.2 i (p.charged i a).1 (q.charged i f).1⟩
  · rw [List.map_append]
    exact distinct_cat.mpr ⟨(distinct_cat.mp p.order.diff).1,(distinct_cat.mp q.order.diff).1,
      fun i a f => d.2.2 _ (wideBefore_pins p a) (wideBefore_pins q f)⟩
  · rw [absolute,vs,isum_cat,←reorder d.1 p.order,←reorder d.2.1 q.order,isum_cat,
      isum_cat,List.map_append,isum_cat,List.length_append,p.count,q.count]
    have x := total_lt (l:=m.map G.wideOwn) G.earn 7 (fun _ f => small_earn h (wideAfter_pins p f))
    have y := total_lt (l:=r.map G.wideOwn) G.earn 1
      (fun _ f => by rw [unit_earn h (wideAfter_pins q f)]; exact Int.le_refl _)
    rw [List.length_map] at x y
    omega
  · have s := p.order.len d.1
    rw [List.length_append,List.length_map,List.length_map] at s
    rw [List.length_append]
    omega
  · intro a v f
    have g := (p.order.members v).mpr f
    have u : m=[] := by cases m with
      | nil => rfl
      | cons _ _ => rw [List.length_cons] at a; omega
    rw [u,List.map_nil,List.append_nil] at g
    rw [List.map_append]; exact mem_cat.mpr (.inl g)

structure WideHeld (G : Net I) (ρ : I → Int) : Prop where
  member : ∀ i, ρ i∈G.wideRows
  read : ∀ i, G.wideOwn (ρ i)=G.pin i
  unique : ∀ i j, ρ i=ρ j → i=j
  rest : ∀ r, r∈G.wideRows → (∀ i, ρ i≠r) → G.wideOwn r∈G.base

theorem wideHold (h : G.Sound) : ∃ ρ, G.WideHeld ρ := by
  have e := singletons G.widePin_bundle
  have f (i : I) : ∃ r, r∈G.wideAdded ∧ G.wideOwn r=G.pin i := by
    have a := h.chosen i
    rw [←e] at a
    exact List.mem_map.mp a
  let ρ := fun i => Classical.choose (f i)
  have pick (i : I) : ρ i∈G.wideAdded ∧ G.wideOwn (ρ i)=G.pin i := Classical.choose_spec (f i)
  refine ⟨ρ,⟨?_,fun i => (pick i).2,?_,?_⟩⟩
  · intro i; rw [wideRows_pair]; exact mem_cat.mpr (.inr (pick i).1)
  · intro i j eq
    exact pin_inject (distinct_cat.mp h.diff).2.1 i j (h.all i) (h.all j)
      (by rw [←(pick i).2,←(pick j).2,eq])
  intro r m away
  rw [wideRows_pair] at m
  rcases mem_cat.mp m with m|m
  · exact G.wideMain_bundle.mem _ m
  have v := G.widePin_bundle.mem _ m
  obtain ⟨i,_,q⟩ := List.mem_map.mp v
  have d : distinct (G.wideAdded.map G.wideOwn) := by rw [e]; exact (distinct_cat.mp h.diff).2.1
  exact (away i (map_inj d _ _ (pick i).1 m ((pick i).2.trans q))).elim

theorem WideSample.selection {c b : List Int} {k : Nat} {w : Word}
    (p : WideSample G (fun r => LoopLock.clean G.wideSide r 2 w) c b k) (x : I → Bool) :
    Ternary.Selection G.wideSide 2 G.wideRows (G.widePaint x) w c [] b := by
  refine ⟨p.free,fun j _ _ => G.signed_mass x _ p.once j,fun j a => (p.charge _ a).2,
    fun j a => (p.charge _ a).1,p.clean,?_⟩
  simp [mass,total_zero]; omega

theorem WideSample.read {c b r : List Int} {k : Nat} {good : Int → Prop}
    (p : WideSample G good c b k) (d : distinct r) (e : ∀ i, i∈r ↔ i∈c) :
    Order (c.map G.wideOwn) (r.map G.wideOwn) :=
  ⟨distinct_map d (fun i j hi hj => map_inj p.once i j ((e _).mp hi) ((e _).mp hj)),
     map_equiv e⟩


end LoopLock.Family.Net

