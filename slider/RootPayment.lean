-- SPDX-License-Identifier: MIT
import RootHead

/-!
端头分账的两个取值。根没有邻接该端头时，U、N 两块及其单管外分量合付至少十六步。
若只付十二步，则端头星格一定落在根分量。
-/
namespace Physical
open TileCharge
variable {k : Nat} {β : Pos k} {B : Board k} {qs : List (Pos k)}
variable {d : RootPlan} {i j : Bool} {s vis xs : List Cell} {a : Zone}
variable {zs os ss r : Zones} {f : Bool → List Cell} {vs : List Nat}

def Attaches (d : RootPlan) (a : Zone) (i : Bool) :=
  ∃ x, x ∈ a.sites ∧ ∃ y, y ∈ (d.head i).U.labels ∧ Adj x y

def TipCost (d : RootPlan) (xs : List Cell) (f : Bool → List Cell) (i : Bool) :=
  bill (d.head i).U.labels xs + bill (d.head i).N.labels xs + 2*(f i).length

theorem Groups.unselected (g : Groups d s a zs os [] ss)
    (st : RootStatic d β B) (choice : Selected d a i) : ¬ Attaches d a (!i) := by
  rintro ⟨x,hx,y,hy,e⟩
  have q := ((st.caps (!i)).own _ hy).1
  have arm := (g.div.arms _ (by simp : a ∈ a::zs) _).mpr ⟨x,hx,y,e,q⟩
  rcases choice.only _ arm with eq | eq
  · exact (st.different (!i)).1 eq.symm
  exact (st.different i).2.1 eq.symm

theorem Groups.close_length (g : Groups d s a zs os [] ss)
    (st : RootStatic d β B) (choice : Selected d a i) (close : Attaches d a i) :
    d.tip i + d.depth ≤ a.sites.length + 1 := by
  obtain ⟨x,hx,y,hy,e⟩ := close
  have reach := (st.caps i).limit hy e
  have dist := g.span st choice hx
  omega

theorem Groups.middle_length (g : Groups d s a zs os [] ss)
    (st : RootStatic d β B) (choice : Selected d a i) (middle : ¬ Squeezed d a i) :
    d.tip i + d.depth ≤ a.sites.length + 2 := by
  apply Classical.byContradiction
  intro narrow
  apply middle
  intro x hx
  have span := g.span st choice hx
  omega

theorem Accounts.rim (acc : Accounts d ss f r)
    (st : RootStatic d β B) (foot : Footprint d vis s) (g : Groups d s a zs os [] ss)
    (away : ¬ Attaches d a i)
    {x y : Cell} (hx : x ∈ vis) (xu : x ∉ (d.head i).U.labels) (xn : x ∉ (d.head i).N.labels)
    (hy : y ∈ (d.head i).U.labels) (e : Adj x y) : x ∈ f i := by
  have ext := (st.caps i).near x y xu xn hy e
  obtain ⟨q,c⟩ := (st.caps i).own y hy
  exact (acc.near_cap g ((foot.spec _).mpr ⟨hx,ext⟩) q e c).resolve_left
    (fun inside => away ⟨x,inside,y,hy,e⟩)

theorem Walk.two_rim (h : Walk β B β qs id β) (st : RootStatic d β B)
    (foot : Footprint d ((β::qs).map emb) s)
    (g : Groups d s a zs os [] ss) (acc : Accounts d ss f r) (away : ¬ Attaches d a i)
    (cheap : bill (d.head i).U.labels (names B β qs).reverse ≤ 6) : 2 ≤ (f i).length := by
  obtain ⟨x,hx,star,xu,e⟩ := h.stars st cheap
  obtain ⟨u,n,touch,_⟩ := (st.caps i).rim
  have gate : (d.head i).U.g ∈ (d.head i).U.labels := by simp [Mark.labels]
  have one := acc.rim st foot g away star u n gate touch
  have free : x ∈ s := (foot.spec _).mpr ⟨hx,(st.caps i).star _ xu e⟩
  have two := acc.closed g one free (Junction.Adj.symm e)
  have ne : x ≠ d.star i := by
    intro eq
    subst x
    unfold Adj at e
    omega
  have len := subset_length [x,d.star i] (f i) (by simp [Unique,ne]) (by
    intro y hy
    simp at hy
    rcases hy with rfl | rfl <;> assumption)
  exact len

theorem Walk.sealed (h : Walk β B β qs id β) (st : RootStatic d β B)
    (foot : Footprint d ((β::qs).map emb) s)
    (g : Groups d s a zs os [] ss) (acc : Accounts d ss f r) (away : ¬ Attaches d a i)
    (zero : (f i).length = 0) :
    Sealed (d.head i).U (d.head i).N (emb β) id (names B β qs).reverse := by
  obtain ⟨_,_,_,trace⟩ := h.from_solved
  intro x hx y hy e
  rw [trace,mem_rev] at hx
  by_cases xu : x ∈ (d.head i).U.labels
  · exact .inl xu
  by_cases xn : x ∈ (d.head i).N.labels
  · exact .inr xn
  have hit := acc.rim st foot g away hx xu xn hy e
  have pos := subset_length [x] (f i) (by simp [Unique]) (by simpa using hit)
  simp [zero] at pos

theorem Walk.large_tip (h : Walk β B β qs id β) (st : RootStatic d β B)
    (foot : Footprint d ((β::qs).map emb) s)
    (g : Groups d s a zs os [] ss) (acc : Accounts d ss f r) (away : ¬ Attaches d a i) :
    16 ≤ TipCost d (names B β qs).reverse f i := by
  obtain ⟨c,run,mirror,_⟩ := h.from_solved
  obtain ⟨ou,cu⟩ := st.mark mirror _ (d.in_caps i).1
  obtain ⟨onb,cn⟩ := st.mark mirror _ (d.in_caps i).2
  have finish : c (emb β) ∉ (d.head i).U.labels := by
    have fixed := st.fixed β (by rw [st.home,st.free])
    have home := mirror β
    rw [fixed] at home
    rwa [home]
  unfold TipCost
  have sixU := run.six _ ou cu
  have sixN := run.six _ onb cn
  by_cases cheap : bill (d.head i).U.labels (names B β qs).reverse ≤ 6
  · have two := h.two_rim st foot g acc away cheap
    omega
  have evenU := run.even_four _ ou cu
  by_cases fee : 0 < (f i).length
  · omega
  by_cases low : bill (d.head i).N.labels (names B β qs).reverse ≤ 6
  · have lock := h.sealed st foot g acc away (by omega)
    have hi := run.cap_twelve (st.caps i).channel ou onb finish cu cn low lock
    omega
  have evenN := run.even_four _ onb cn
  omega

theorem Walk.small_tip (h : Walk β B β qs id β) (st : RootStatic d β B)
    (foot : Footprint d ((β::qs).map emb) s) (g : Groups d s a zs os [] ss)
    (acc : Accounts d ss f r) (i : Bool) :
    12 ≤ TipCost d (names B β qs).reverse f i ∧
    (TipCost d (names B β qs).reverse f i ≤ 12 → d.star i ∈ a.sites) := by
  obtain ⟨_,run,mirror,_⟩ := h.from_solved
  obtain ⟨ou,cu⟩ := st.mark mirror _ (d.in_caps i).1
  obtain ⟨onb,cn⟩ := st.mark mirror _ (d.in_caps i).2
  have sixU := run.six _ ou cu
  have sixN := run.six _ onb cn
  unfold TipCost
  constructor
  · omega
  intro low
  obtain ⟨_,_,seen,_⟩ := h.stars st (i := i) (by omega)
  obtain ⟨_,_,edge,ext⟩ := (st.caps i).rim
  have gate : (d.head i).U.g ∈ (d.head i).U.labels := by simp [Mark.labels]
  obtain ⟨q,c⟩ := (st.caps i).own _ gate
  have hit := acc.near_cap g ((foot.spec _).mpr ⟨seen,ext⟩) q edge c
  apply hit.resolve_right
  intro dead
  have size := subset_length [d.star i] (f i) (by simp [Unique]) (by simpa using dead)
  simp at size
  omega

#print axioms Walk.two_rim
#print axioms Walk.large_tip
#print axioms Walk.small_tip

end Physical
