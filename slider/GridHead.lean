-- SPDX-License-Identifier: MIT
import GridPicture

/-!
角落头部只使用实际微块公式。端头 U 的其他共边管格只能属于 N，
星格的其他三个方向为空，侧管最小轴向位置属于 F 或 B 的非门格。
-/
namespace Grid
open TileCharge Physical Coarse Upper
variable {a : Drawing} {d : RootPlan} {b : Scale}
variable {x y : Cell} {i : Bool} {j k : Nat}

theorem Print.offset (h : Print a d b) (reg : d.corner x = true)
    (tx : d.tube x = some j) :
    (j = d.P ∧ -30 ≤ x.1-x.2 ∧ x.1-x.2 ≤ 30) ∨
    (j = d.Q false ∧ (1900*d.scale : Nat) ≤ x.1-x.2 + 7) ∨
    (j = d.Q true ∧ (1900*d.scale : Nat) ≤ x.2-x.1 + 7) := by
  rcases h.layout reg tx with ⟨eq,t⟩ | ⟨l,eq,t⟩
  · unfold RootPlan.trunk at t
    exact .inl ⟨eq,by omega,by omega⟩
  have bound := d.tip_lo l
  cases l with
  | false =>
    simp [RootPlan.branch,along,across] at t
    exact .inr (.inl ⟨eq,by omega⟩)
  | true =>
    simp [RootPlan.branch,along,across] at t
    exact .inr (.inr ⟨eq,by omega⟩)

theorem Print.apart (pr : Print a d b) : Separated d.tube := by
  intro x y j k tx ty e
  by_cases eq : j = k
  · exact eq
  rcases pr.close tx ty eq (by rw [adj_md e]; omega) with ⟨hx,hy⟩ | ⟨hx,hy,_⟩
  · have ox := pr.offset hx tx
    have oy := pr.offset hy ty
    have := d.large
    unfold Adj at e
    rcases ox with ⟨_,_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;>
      rcases oy with ⟨_,_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;> omega
  exact pr.picture.separated d.positive x y j k
    (by simp [RootPlan.remote,hx,tx]) (by simp [RootPlan.remote,hy,ty]) e

-- 这个窗口恰好覆盖叶块以及 U 和星格的全体邻居。
def Window (d : RootPlan) (i : Bool) (x : Cell) :=
  (d.tip i : Int)-2 ≤ along i x ∧ along i x ≤ (d.tip i : Int)+3 ∧
    -1 ≤ across i x ∧ across i x ≤ 5

theorem Window.in_corner (w : Window d i x) (pr : Print a d b) : d.corner x = true := by
  rw [pr.corner]
  have bound := pr.tip_bound i
  have lo := d.tip_lo i
  have sc := b.thick
  cases i <;> simp [inCorner,MD,corner0,Window,along,across] at w ⊢ <;> omega

theorem Print.sole (pr : Print a d b) (w : Window d i x) (tx : d.tube x = some j) :
    j = d.Q i ∧ (CapCell d i x ∨ Ray d i x) := by
  have sc := d.large
  rcases pr.origin (w.in_corner pr) tx with ⟨_,t⟩ | ⟨l,eq,loc⟩
  · cases i <;> simp [Window,RootPlan.trunk,RootPlan.depth,along,across] at w t <;> omega
  have branch : d.branch l x := by
    rcases loc with cap | ray
    · have h := cap.hull
      unfold RootPlan.branch
      omega
    unfold RootPlan.branch
    unfold Ray at ray
    omega
  have same : i = l := by
    have bound := d.tip_lo l
    cases i <;> cases l <;> simp [Window,RootPlan.branch,along,across] at w branch ⊢ <;> omega
  subst l
  exact ⟨eq,loc⟩

theorem Print.on_branch (pr : Print a d b) (flag : d.corner x = true)
    (tx : d.tube x = some (d.Q i)) : CapCell d i x ∨ Ray d i x := by
  rcases pr.origin flag tx with ⟨eq,_⟩ | ⟨l,eq,loc⟩
  · exact False.elim ((pr.different i).1 eq.symm)
  by_cases same : i = l
  · rwa [same]
  have flip : l = !i := by cases i <;> cases l <;> simp_all
  exact False.elim ((pr.different i).2 (eq.trans (congrArg d.Q flip)))

-- 此处只需具体材料表给出端头和四块叶。所属管与门的后果都由几何推出。
structure Stock (d : RootPlan) : Prop where
  head : ∀ i, d.head i = Corner.head (d.tip i) i
  leaves : ∀ i m, m ∈ Corner.leaves (d.tip i) i → m ∈ d.body
  covered : ∀ m, m ∈ d.marks → ∀ x, x ∈ m.labels → d.tube x ≠ none

theorem Stock.u (st : Stock d) (i : Bool) : (d.head i).U = Corner.U (d.tip i) i := by
  rw [st.head]
  rfl

theorem Stock.n (st : Stock d) (i : Bool) : (d.head i).N = Corner.N (d.tip i) i := by
  rw [st.head]
  rfl

theorem Stock.cap (st : Stock d) (pr : Print a d b) (i : Bool)
    (hit : CapCell d i x) : d.tube x = some (d.Q i) ∧ d.corner x = true := by
  have h := hit.hull
  have w : Window d i x := by unfold Window; omega
  obtain ⟨m,hm,mem⟩ := hit
  have present : m ∈ d.marks := by
    rcases List.mem_cons.mp hm with head | rest
    · rw [head,← st.u]
      exact (d.in_caps _).1
    exact RootPlan.body_in (st.leaves i _ rest)
  cases tx : d.tube x with
  | none => exact False.elim (st.covered _ present _ mem tx)
  | some j => exact ⟨congrArg some (pr.sole w tx).1,w.in_corner pr⟩

theorem Stock.rim (st : Stock d) (pr : Print a d b)
    (xout : x ∉ (d.head i).U.labels) (nout : x ∉ (d.head i).N.labels)
    (yin : y ∈ (d.head i).U.labels) (e : Adj x y) : d.tube x = none := by
  rw [st.u,Corner.U,stamp_rel] at xout yin
  rw [st.n,Corner.N,stamp_rel] at nout
  have w : Window d i x := by
    cases i <;> simp [Window,Relative,along,across,Adj] at yin e ⊢ <;> omega
  cases tx : d.tube x with
  | none => rfl
  | some j =>
    have rel : along i x ≤ (d.tip i : Int)+2 ∧ across i x ≤ 2 ∧
        (along i x = (d.tip i : Int)+2 → 0 ≤ across i x ∧ across i x ≤ 1) ∧
        ((d.tip i : Int) ≤ along i x ∨ across i x ≤ 1) := by
      cases i <;> simp [Relative,along,across,Adj] at yin e ⊢ <;> omega
    rcases (pr.sole w tx).2 with ⟨m,hm,hx⟩ | ray
    · simp [Corner.capMarks,Corner.leaves] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl <;>
        simp only [Corner.U,Corner.H,Corner.G,Corner.F,Corner.B,stamp_rel,Relative] at hx xout <;> omega
    unfold Ray at ray
    unfold Relative at nout
    omega

theorem Stock.star (st : Stock d) (pr : Print a d b)
    (xout : x ∉ (d.head i).U.labels) (e : Adj x (d.star i)) : d.tube x = none := by
  rw [st.u,Corner.U,stamp_rel] at xout
  have w : Window d i x := by
    cases i <;> simp [Window,RootPlan.star,coord,along,across,Adj] at e ⊢ <;> omega
  have rel : along i x ≤ (d.tip i : Int) ∧ across i x ≤ 1 := by
    cases i <;> simp [RootPlan.star,coord,along,across,Adj] at e ⊢ <;> omega
  cases tx : d.tube x with
  | none => rfl
  | some j =>
    rcases (pr.sole w tx).2 with ⟨m,hm,hx⟩ | ray
    · simp [Corner.capMarks,Corner.leaves] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl <;>
        simp only [Corner.U,Corner.H,Corner.G,Corner.F,Corner.B,stamp_rel,Relative] at hx xout <;> omega
    unfold Ray at ray
    omega


theorem CapCell.extreme (h : CapCell d i x)
    (edge : along i x = (d.tip i : Int)-2) :
    ∃ m, m ∈ Corner.leaves (d.tip i) i ∧ x ∈ m.labels ∧ x ≠ m.g := by
  obtain ⟨m,hm,hx⟩ := h
  simp [Corner.capMarks,Corner.leaves] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · simp only [Corner.U,stamp_rel,Relative] at hx
    omega
  · simp only [Corner.H,stamp_rel,Relative] at hx
    omega
  · simp only [Corner.G,stamp_rel,Relative] at hx
    omega
  · refine ⟨_,by simp [Corner.leaves],hx,?_⟩
    intro eq
    rw [eq,Corner.F,Corner.stamp_gate] at edge
    cases i <;> simp [Corner.loc,coord,along,bit] at edge <;> omega
  · refine ⟨_,by simp [Corner.leaves],hx,?_⟩
    intro eq
    rw [eq,Corner.B,Corner.stamp_gate] at edge
    cases i <;> simp [Corner.loc,coord,along,bit] at edge <;> omega

theorem Stock.exact (st : Stock d) (pr : Print a d b)
    (ready : Ready d.sw d.tube corner0 d.body)
    (away : ∀ m, m ∈ d.body → d.sw.active m = true → ∀ i, d.sw.pipe m ≠ d.Q i)
    (i : Bool) : HeadStatic d i := by
  refine ⟨?_,?_,?_,?_,fun _ _ => st.rim pr,fun _ => st.star pr,?_⟩
  · rw [st.u,Corner.U,Corner.stamp_gate]
    simp [Corner.loc,bit]
  · rw [st.u,Corner.U,Corner.stamp_lo]
    simp [Corner.loc]
  · rw [st.n,Corner.N,Corner.stamp_lo]
    rfl
  · intro y hy
    apply st.cap pr
    rw [st.u] at hy
    exact ⟨_,by simp [Corner.capMarks],hy⟩
  intro x reg tx edge
  rcases pr.on_branch reg tx with cap | ray
  · obtain ⟨m,hm,hx,off⟩ := cap.extreme edge
    have here : m ∈ d.body := st.leaves i _ hm
    refine ⟨m,here,?_,hx,off,?_⟩
    · cases act : d.sw.active m with
      | false => rfl
      | true =>
        have gate := ready.door _ here act
        have own := gate.inside x (gate.bridge x hx)
        exact False.elim (away _ here act i (Option.some.inj (own.symm.trans tx)))
    intro y hy
    exact (st.cap pr i ⟨m,List.mem_cons.mpr (.inr hm),hy⟩).1
  unfold Ray at ray
  omega

#print axioms Print.apart
#print axioms Stock.rim
#print axioms Stock.star
#print axioms Stock.exact

end Grid
