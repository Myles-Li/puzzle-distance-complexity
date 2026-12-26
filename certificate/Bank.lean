-- SPDX-License-Identifier: MIT
-- 静态管表上的操作。按管号收集一次，每个单元的闭包、标签和计数均与排列顺序无关。
import Tally

namespace Upper.Network
open TileCharge Units Pipe

def collect (bank : Nat → Net) : List Nat → Net
  | [] => []
  | i::ids => bank i ++ collect bank ids

variable {bank : Nat → Net} {ids : List Nat} {P : Cell → Prop}

theorem collect_mem {u : Unit} :
    u ∈ collect bank ids ↔ ∃ j ∈ ids, u ∈ bank j := by
  induction ids with
  | nil => simp [collect]
  | cons j ids ih =>
    rw [collect,mem_cat,ih]
    constructor
    · rintro (h | ⟨x,hx,g⟩)
      · exact ⟨j,by simp,h⟩
      · exact ⟨x,List.mem_cons.mpr (.inr hx),g⟩
    · rintro ⟨x,hx,g⟩
      rcases List.mem_cons.mp hx with rfl | h
      · exact .inl g
      · exact .inr ⟨x,h,g⟩

theorem collect_has {p : Cell} :
    Has (collect bank ids) p ↔ ∃ j ∈ ids, Has (bank j) p := by
  constructor
  · rintro ⟨u,hu,hp⟩
    obtain ⟨j,hj,g⟩ := collect_mem.mp hu
    exact ⟨j,hj,u,g,hp⟩
  · rintro ⟨j,hj,u,hu,hp⟩
    exact ⟨u,collect_mem.mpr ⟨j,hj,hu⟩,hp⟩

theorem collect_cl (cl : Closed (collect bank ids) P) (j : Nat) (hj : j ∈ ids) :
    Closed (bank j) P := fun u hu => cl u (collect_mem.mpr ⟨j,hj,hu⟩)

theorem collect_all (all : ∀ j, All P (bank j)) (ids : List Nat) :
    All P (collect bank ids) := by
  intro p hp
  obtain ⟨j,_,h⟩ := collect_has.mp hp
  exact all j p h

theorem collect_pack (dist : Junction.distinct ids)
    (each : ∀ j ∈ ids, Units.Packed (bank j))
    (dis : ∀ j ∈ ids, ∀ k ∈ ids, j ≠ k → Sep (bank j) (bank k)) :
    Units.Packed (collect bank ids) := by
  induction ids with
  | nil => trivial
  | cons i ids ih =>
    obtain ⟨fresh,tail⟩ := dist
    have more (j : Nat) (h : j ∈ ids) : j ∈ i::ids := List.mem_cons.mpr (.inr h)
    refine pack_cat.mpr ⟨each _ (by simp),ih tail (fun j hj => each j (more _ hj))
      (fun j hj k hk => dis j (more _ hj) k (more _ hk)),?_⟩
    intro p hp h
    obtain ⟨j,hj,g⟩ := collect_has.mp h
    have neq : i ≠ j := fun e => fresh (e.symm ▸ hj)
    exact dis i (by simp) j (more _ hj) neq p hp g

theorem collect_fee {f : Mark → Bool} (ok : ∀ j ∈ ids, Compensated f (bank j)) :
    Compensated f (collect bank ids) := by
  induction ids with
  | nil => exact .plain (by simp [collect])
  | cons j ids ih =>
    exact .cat (ok _ (by simp)) (ih (fun k hk => ok k (List.mem_cons.mpr (.inr hk))))

-- 原问题中根管从空格所在的方块启动。下列静态条件还保留改门前的拼圈及切边。
inductive Lead : Net → Mark → Prop where
  | first {m : Mark} {s : List Hop} {x : Cell} : Track m.lo s x →
      Lead (Unit.box m :: net s) m

theorem Lead.reach {s : Net} {m : Mark} (h : Lead s m) :
    Unit.box m ∈ s ∧ Reach s m.g := by
  cases h with
  | @first m tail x track =>
    refine ⟨by simp,?_⟩
    intro P cl start
    have first : ∀ i, (Unit.box m).Has i → P i := (closed_cons.mp cl).1 (.inl start)
    have full : Full P m.lo := fun i hi => first i ((box_pad _ _).mpr hi)
    exact all_cons.mpr ⟨first,track.fire (closed_cons.mp cl).2 full⟩

theorem Lead.of_mosaic {a : Mosaic} (legal : a.Legal) {p : Cell} (root : a.Free p .west) :
    ∃ s, Lead s (tile p false false) ∧ Units.Packed s ∧ (∀ i, Has s i ↔ a.Occ i) := by
  obtain ⟨hs,ring,space,doors⟩ := Mosaic.exists_loop legal
  obtain ⟨t,path,same,_⟩ := ring.break_at (doors _ _ root)
  have swap := (SameSpace.box (m := (Side.wall p .west).m)
    (n := tile p false false) rfl).cat (SameSpace.refl (net t))
  have data := space.trans (same.trans swap)
  exact ⟨_,.first path,data.pack.mp (Mosaic.packed legal),fun i => (data.same i).symm.trans (a.cover _)⟩

theorem Lead.start {i : Nat} {m : Mark} {u : List Nat} (h : Lead (bank i) m)
    (none : ∀ j, j ∉ i::u → bank j = []) :
    Seed bank u (collect bank (i::u)) m.g := by
  intro P cl p
  have root := h.reach.2 P (collect_cl cl i (by simp)) p
  refine ⟨?_,fun lit => collect_all lit _⟩
  intro j hj
  by_cases same : j = i
  · subst j
    exact root
  · rw [none j (by simp [same,hj])]
    exact all_nil P

#print axioms Lead.of_mosaic
#print axioms Lead.start
#print axioms collect_pack

end Upper.Network
