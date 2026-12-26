-- SPDX-License-Identifier: MIT
-- 精确计算已激活的格数。方块必须占四格，单格连接必须各占一格。
-- 因而所有编译路线都满足长度 ≤ 2 n² − 2，无须事先限制错配数。
import SurveyCode

namespace Upper
open TileCharge Units

def Unit.sites : Unit → List Cell
  | .dot p => [p]
  | .box m => m.labels

theorem Unit.sites_ok (u : Unit) :
    Unique u.sites ∧ ∀ p, p ∈ u.sites ↔ u.Has p := by
  cases u with
  | dot p => simp [sites,Unique,Has,tree,Tree.Has]
  | box m => exact ⟨m.uniques.2,fun _ => Iff.rfl⟩

namespace Units

def footprint : Net → List Cell
  | [] => []
  | u::r => u.sites ++ footprint r

theorem footprint_mem (s : Net) (p : Cell) : p ∈ footprint s ↔ Has s p := by
  induction s with
  | nil => simp [footprint,Has]
  | cons u s ih => rw [footprint,mem_cat,ih,has_cons,u.sites_ok.2]

theorem footprint_size (s : Net) :
    (footprint s).length = 4*total Unit.boxes s + total Unit.dots s ∧
    s.length = total Unit.boxes s + total Unit.dots s := by
  induction s with
  | nil => simp [footprint,total]
  | cons u s ih =>
    cases u <;> simp only [footprint,List.length_append,List.length_cons,Unit.sites,
      Mark.labels,List.length_nil,total,Unit.boxes,Unit.dots] <;> omega

variable {n : Nat} {s : Net} {u : Unit} {t : Tree}

theorem Packed.footprint_once (h : Packed s) : Unique (footprint s) := by
  induction s with
  | nil => trivial
  | cons u s ih =>
    apply unique_append _ _ u.sites_ok.1 (ih h.2)
    exact fun p a b => h.1 p ((u.sites_ok.2 p).mp a) ((footprint_mem _ p).mp b)

theorem Packed.volume (h : Packed s) (win : ∀ p, Has s p → On n p) :
    4*total Unit.boxes s + total Unit.dots s ≤ n*n := by
  rw [← (footprint_size _).1,← Forge.Survey.cells_size n]
  exact subset_length _ _ h.footprint_once
    (fun p hp => Forge.cells_cover (win p ((footprint_mem _ _).mp hp)))

theorem Packed.length_le (h : Packed s) (win : ∀ p, Has s p → On n p) : s.length ≤ n*n := by
  have := h.volume win
  rw [(footprint_size _).2]
  omega

theorem Split.length {r : Net} (cut : Split s t r) : s.length = t.units.length + r.length := by
  rw [(footprint_size s).2,(footprint_size t.units).2,(footprint_size r).2,
    cut.2.2.2.2 Unit.boxes,cut.2.2.2.2 Unit.dots]
  omega

theorem Assembled.length {p : Cell} (h : Assembled s p t) : t.units.length = s.length := by
  rw [(footprint_size _).2,(footprint_size s).2,(tree_counts _).1,(tree_counts _).2,
    h.2.2.2.1,h.2.2.2.2]

end Units

namespace Network.Dual
open Physical (RootPlan RootStatic Pos Board)
variable {a : Dual} {d : RootPlan} {i : Bool} {vs : List Nat} {n : Nat} {β : Pos n} {B : Board n}

theorem area (st : RootStatic d β B) (cover : Complete d)
    (tree : Junction.Tree d.g (d.remaining i) vs) (aok : a.Static d i vs n) :
    let s := a.netOf d i vs
    s.length ≤ n*n ∧ d.cost i vs + 2 + 2 * d.marks.length ≤ 2*(n*n) := by
  obtain ⟨_,pack,_,_,fit,_,eq⟩ := prepared st cover tree aok
  have lim := pack.volume fit
  have boxes : d.marks.length ≤ total Unit.boxes (a.netOf d i vs) := by
    rw [netOf,total_cat,(budget st aok).1]
    omega
  exact ⟨pack.length_le fit,by omega⟩

#print axioms Units.Packed.volume
#print axioms area
end Network.Dual
end Upper
