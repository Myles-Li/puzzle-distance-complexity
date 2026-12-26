-- SPDX-License-Identifier: MIT
import RootZones

/-!
由实际合法走法导出外格集合与所有管均已访问。管外每个不同格除根空格外至少两步。
不假设任何位置访问次数上界，也不要求给定走法是最短解。
-/
namespace Physical
open TileCharge

variable {k : Nat} {β : Pos k} {B : Board k} {d : RootPlan}
variable {qs : List (Pos k)} {s vis : List Cell} {c : Arr}

structure Footprint (d : RootPlan) (vis s : List Cell) : Prop where
  conn : Junction.Connected vis
  meet : ∀ i, i ∈ d.ids → ∃ p, p ∈ vis ∧ d.tube p = some i
  start : corner0 ∈ s
  uniq : Unique s
  spec : ∀ p, p ∈ s ↔ p ∈ vis ∧ d.tube p = none

theorem RootStatic.mark (h : RootStatic d β B) (eq : Mirrors B c)
    (m : Mark) (hm : m ∈ d.marks) : emb β ∉ m.labels ∧ m.cycled c := by
  refine ⟨fun mem => h.covered m hm _ mem ?_, eq.square (h.square m hm)⟩
  rw [h.home,h.free]

theorem Footprint.open_cells (f : Footprint d vis s) : OpenCells d.tube s :=
  fun p hp => ((f.spec p).mp hp).2

theorem Walk.footprint (h : Walk β B β qs id β) (st : RootStatic d β B) :
    ∃ s, Footprint d ((β::qs).map emb) s := by
  obtain ⟨s,uniq,spec⟩ := select_cells ((β::qs).map emb) (fun x => d.tube x = none)
  refine ⟨s,h.connected,?_,(spec _).mpr ⟨?_,st.free⟩,uniq,spec⟩
  · intro i hi
    obtain ⟨m,hm,inside⟩ := st.witness i hi
    obtain ⟨p,slot,tile⟩ := (st.square m hm).1
    have diff : id p ≠ B p := by
      intro he
      have bad := m.distances.1
      have eq : m.a = m.b := tile.symm.trans ((congrArg emb he.symm).trans slot)
      simp [eq,MD] at bad
    exact ⟨m.b,List.mem_map.mpr ⟨p,h.changed diff,slot⟩,inside⟩
  · exact List.mem_map.mpr ⟨β,by simp,st.home⟩

theorem cover_parts (ms : List Mark) (x : Cell) (hx : x ∈ coverList ms) :
    ∃ m, m ∈ ms ∧ x ∈ m.labels := by
  induction ms with
  | nil => contradiction
  | cons m ms ih =>
    rw [coverList,append_mem] at hx
    rcases hx with head | tail
    · exact ⟨m,by simp,head⟩
    obtain ⟨a,ha,mem⟩ := ih tail
    exact ⟨a,by simp [ha],mem⟩

theorem pairs_except (u : Cell) (xs s : List Cell) (uniq : Unique s)
    (paid : ∀ p, p ∈ s → p ≠ u → 2 ≤ moves p xs) :
    2*s.length ≤ bill s xs + if u ∈ s then 2 else 0 := by
  induction s with
  | nil => simp
  | cons i s ih =>
    obtain ⟨notin,us⟩ := uniq
    have recov := ih us (fun p hp => paid p (by simp [hp]))
    rw [bill,List.length_cons]
    by_cases eq : i = u
    · subst i
      simp [notin] at recov ⊢
      omega
    have head := paid i (by simp) eq
    simp only [List.mem_cons,Ne.symm eq,false_or]
    omega

theorem Walk.full_bill (h : Walk β B β qs id β) (st : RootStatic d β B)
    (f : Footprint d ((β::qs).map emb) s) :
    bill (coverList d.marks) (names B β qs).reverse + 2*s.length ≤ qs.length+2 := by
  obtain ⟨c,run,mirror,trace⟩ := h.from_solved
  have dis : ∀ p, p ∈ coverList d.marks → p ∉ s := by
    intro p hp ins
    obtain ⟨m,hm,mem⟩ := cover_parts _ _ hp
    exact st.covered m hm _ mem (f.open_cells p ins)
  have all := bill_le_length _ (names B β qs).reverse (unique_append _ _ st.unique f.uniq dis)
  rw [bill_append,List.length_reverse,length_names] at all
  have pairs := pairs_except (emb β) (names B β qs).reverse s f.uniq
  have pay : ∀ p, p ∈ s → p ≠ emb β → 2 ≤ moves p (names B β qs).reverse := by
    intro p hp ne
    obtain ⟨mem,out⟩ := (f.spec p).mp hp
    have vis : p ∈ visits (emb β) id (names B β qs).reverse := by
      rw [trace,mem_rev]
      exact mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    have same := mirror i
    rw [st.fixed i out] at same
    exact run.fixed _ ne same.symm (run.touched _ ne (fun _ _ he => he) vis)
  have pair := pairs pay
  split at pair <;> omega

theorem Walk.short_footprint (h : Walk β B β qs id β) (st : RootStatic d β B)
    (budget : qs.length ≤ d.limit) (f : Footprint d ((β::qs).map emb) s) :
    s.length ≤ d.allowance + 1 := by
  obtain ⟨c,run,mirror,_⟩ := h.from_solved
  have basecost := run.sixes d.marks (st.mark mirror)
  have billall := h.full_bill st f
  unfold RootPlan.limit RootPlan.base at budget
  omega

variable {a : Zone} {zs os es ss : Zones}

theorem Groups.reached (g : Groups d s a zs os es ss)
    (f : Footprint d vis s) : ∃ i, i ∈ a.arms := by
  have root : a ∈ a::zs := by simp
  apply Classical.byContradiction
  intro none_hit
  have cl : ClosedOn vis (fun x => x ∈ a.sites) := by
    intro x _ hx y hy e
    cases ty : d.tube y with
    | none => exact g.div.closed a root x hx y ((f.spec _).mpr ⟨hy,ty⟩) e
    | some i => exact False.elim (none_hit ⟨i,(g.div.arms _ root _).mpr ⟨x,hx,y,e,ty⟩⟩)
  obtain ⟨p,hp,tp⟩ := f.meet d.P (by simp [RootPlan.ids])
  have reached := f.conn.2 _ ⟨corner0,((f.spec _).mp f.start).1,g.first⟩ cl p hp
  have out := f.open_cells p ((g.div.cover _).mpr ⟨a,root,reached⟩)
  rw [out] at tp
  contradiction

-- 已知根分量至少接触一条已访问管，因而可以把该管作为跨割论证的起点。
theorem Groups.linked (g : Groups d s a zs os es ss)
    (st : RootStatic d β B) (f : Footprint d vis s)
    {u : Junction.Tubes} (part : Junction.within u d.ids)
    (parent : ∀ i, i ∈ a.arms → i ∉ u)
    (outer : ∀ z, z ∈ es → ∀ i, i ∈ z.arms → i ∉ u) :
    Junction.linked u (os.map Zone.gap) := by
  obtain ⟨i,hi⟩ := g.reached f
  obtain ⟨_,_,y,_,hy⟩ := (g.div.arms _ (by simp : a ∈ a::zs) _).mp hi
  obtain ⟨p,hp,tp⟩ := f.meet i (st.known y i hy)
  have full := g.div.linked (u := u) st.apart f.spec f.conn
    ⟨p,hp,i,tp,parent i hi⟩ (fun j hj => f.meet j (part _ hj))
  intro cut sub ne
  obtain ⟨c,hc,cross⟩ := full cut sub ne
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hc
  obtain ⟨x,hx,inside⟩ := cross.1
  obtain ⟨w,hw,outside⟩ := cross.2
  have inn := sub x inside
  rcases List.mem_cons.mp hz with eq | tail
  · subst z
    exact False.elim (parent x hx inn)
  rcases (g.lists z).mp tail with main | extra | single
  · exact ⟨z.gap,List.mem_map.mpr ⟨z,main,rfl⟩,cross⟩
  · exact False.elim (outer z extra x hx inn)
  · have eq := arm_eq (g.small z single) hx hw
    exact False.elim (outside (eq ▸ inside))

#print axioms Walk.footprint
#print axioms Walk.full_bill
#print axioms Walk.short_footprint
#print axioms Groups.reached
#print axioms Groups.linked

end Physical
