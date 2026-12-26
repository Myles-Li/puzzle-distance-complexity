-- SPDX-License-Identifier: MIT
import GridReach
/-!
达标路线的管外连通分量恰好记录已选普通交口。
不要求给定走法保持树上的顺序，也不枚举重建树。
-/
namespace Grid.Scan
open Physical TileCharge
variable {n : Nat} {β : Pos n} {B : Board n} {d : RootPlan} {s vis : List Cell}
    {a : Zone} {zs os ss : Zones} {i : Bool} {vs : List Nat} {u v : Nat}

theorem paired_all (foot : Footprint d vis s) (g : Groups d s a zs os [] ss) :
    paired d.tube vis u v=true ↔ ∃ z, z∈a::zs ∧ u∈z.arms ∧ v∈z.arms := by
  obtain ⟨start,step,least⟩ := collect_closed foot u
  rw [paired,List.any_eq_true]
  constructor
  · rintro ⟨y,hy,ty⟩
    let P (x : Cell) := ∃ z, z∈a::zs ∧ u∈z.arms ∧ x∈z.sites
    have seed (x) (hx : x∈s) (tx : Hit d.tube u x) : P x := by
      obtain ⟨z,hz,h⟩ := (g.div.cover x).mp hx
      exact ⟨z,hz,(g.div.arms _ hz _).mpr ⟨x,h,tx⟩,h⟩
    have cl : ClosedOn s P := by
      rintro x _ ⟨z,hz,arm,h⟩ y h' e
      exact ⟨z,hz,arm,g.div.closed z hz x h y h' e⟩
    obtain ⟨z,hz,arm,h⟩ := least P seed cl y hy
    exact ⟨z,hz,arm,(g.div.arms _ hz _).mpr ⟨y,h,hit_iff.mp ty⟩⟩
  rintro ⟨z,hz,h,k⟩
  obtain ⟨x,hx,tx⟩ := (g.div.arms _ hz _).mp h
  obtain ⟨y,hy,ty⟩ := (g.div.arms _ hz _).mp k
  have sub (p) (h : p∈z.sites) : p∈s := (g.div.cover p).mpr ⟨z,hz,h⟩
  refine ⟨y,?_,hit_iff.mpr ty⟩
  exact (g.conn z hz).2 _ ⟨x,hx,start x (sub _ hx) tx⟩
    (fun p hp h q hq e => step p (sub _ hp) h q (sub _ hq) e) y hy

theorem touched (st : RootStatic d β B) (foot : Footprint d vis s)
    (g : Groups d s a zs os [] ss) (r : Recovery d a os i vs) (active : u∈d.rest) :
    ∃ z, z∈os ∧ u∈z.arms := by
  obtain ⟨_,sub,_,np,nq⟩ := st.remaining_info i
  have link := g.linked st foot sub (by
    intro j hj
    rcases r.choice.only j hj with eq|eq
    · rwa [eq]
    rwa [eq]) (by simp)
  have one : Junction.within [u] (d.remaining i) := by
    intro x hx
    have eq : x=u := by simpa using hx
    rw [eq]
    exact List.mem_cons.mpr (.inr active)
  obtain ⟨c,hc,⟨x,hx,k⟩,_⟩ := link [u] one (by simp)
  obtain ⟨z,hz,eq⟩ := List.mem_map.mp hc
  subst c
  have eq : x=u := by simpa using k
  subst x
  exact ⟨z,hz,hx⟩

theorem paired_main (st : RootStatic d β B) (foot : Footprint d vis s)
    (g : Groups d s a zs os [] ss) (r : Recovery d a os i vs) (active : u∈d.rest) (ne : u≠v) :
    paired d.tube vis u v=true ↔ ∃ z, z∈os ∧ u∈z.arms ∧ v∈z.arms := by
  rw [paired_all foot g]
  constructor
  · rintro ⟨z,hz,h,k⟩
    rcases List.mem_cons.mp hz with eq|tail
    · subst z
      obtain ⟨_,_,_,np,nq⟩ := st.remaining_info i
      have left : u∈d.remaining i := List.mem_cons.mpr (.inr active)
      rcases r.choice.only u h with eq|eq
      · exact False.elim (np (eq ▸ left))
      exact False.elim (nq (eq ▸ left))
    rcases (g.lists z).mp tail with main|empty|small
    · exact ⟨z,main,h,k⟩
    · contradiction
    exact False.elim (ne (arm_eq (g.small z small) h k))
  rintro ⟨z,hz,h,k⟩
  exact ⟨z,List.mem_cons.mpr (.inr ((g.lists z).mpr (.inl hz))),h,k⟩

theorem read_bit (st : RootStatic d β B) (foot : Footprint d vis s)
    (g : Groups d s a zs os [] ss) (r : Recovery d a os i vs) (active : u∈d.rest) (ne : u≠v)
    (b : Bool) (decode : ∀ w, w∈vs → (d.g.legs w).length=4 → u∈d.g.legs w →
      (v∈d.g.legs w ↔ b=true)) :
    paired d.tube vis u v=b := by
  have eq : paired d.tube vis u v=true ↔ b=true := by
    rw [paired_main st foot g r active ne]
    constructor
    · rintro ⟨z,hz,h,k⟩
      obtain ⟨w,hw,e,len⟩ := r.full z hz
      rw [e] at h k len
      exact (decode w hw len h).mp k
    intro yes
    obtain ⟨z,hz,h⟩ := touched st foot g r active
    obtain ⟨w,hw,e,len⟩ := r.full z hz
    refine ⟨z,hz,h,?_⟩
    rw [e] at h len ⊢
    exact (decode w hw len h).mpr yes
  cases b
  · cases h : paired d.tube vis u v
    · rfl
    exact False.elim (Bool.false_ne_true (eq.mp h))
  exact eq.mpr rfl

#print axioms paired_main
#print axioms read_bit
end Grid.Scan
