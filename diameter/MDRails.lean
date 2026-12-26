-- SPDX-License-Identifier: MIT
-- 按方块工作。只有真正的双线交点才插入一个双通道模板。
import MDLocate
namespace MDGrid
open MDScene MDVisit
variable {T C : Type} [DecidableEq T] [DecidableEq C] (N : MDFlow.Net T C)

theorem block_pos (x : Crossing N) : 0 < (block N x).1 := by
  have b := x.property.2
  unfold between at b
  change 0 < col N x.val.2.1 x.val.2.2
  omega

theorem core_here {x : Crossing N} {v : Spot} (m : v ∈ xcore N x) : here (block N x) v := by
  obtain ⟨p,k,rfl⟩ := List.mem_map.mp m
  exact here_moved (m:=crossMount N x) rfl (Patch.central _ k)

theorem core_below {x : Crossing N} {v : Spot} (m : v ∈ xcore N x) : below (side N) v :=
  here_fits (core_here N m) (col_lt N _ _) (row_lt N _)
    (fun h => False.elim ((Nat.ne_of_gt (block_pos N x)) h))

theorem core_same {x y : Crossing N} {v : Spot} (m : v ∈ xcore N x) (k : v ∈ xcore N y) :
    x=y := block_inj N (here_unique (core_here N m) (core_here N k))

namespace Rail
def plain : Rail T C → Part
  | .v e b j => Patch.simple b (decide (j = row N e))
  | .h .. => Patch.horiz

def fixing : Rail T C → MDVisit.Mount
  | .v e b j => ⟨center (col N e b) j,west N e,if j=row N e then false else !b⟩
  | .h e i => ⟨center i (row N e),west N e,false⟩

def lay (a : Rail T C) : Rope (Crossing N) :=
  match MDGrid.lookup N (atBlock N a) with
  | some x => splice (crossMount N x) x a.vertical
  | none => .done (MDGrid.install (fixing N a) (plain N a))

variable {a b : Rail T C} {x : Crossing N} {v : Spot}

theorem plain_good (a : Rail T C) : Patch.good (plain N a) := by
  cases a with
  | v => exact Patch.simple_good _ _
  | h => exact Patch.horizontal

theorem fixing_base (a : Rail T C) : (fixing N a).base = base (atBlock N a) :=
  by cases a <;> rfl

theorem lay_linked (a : Rail T C) : Rope.Linked (xport N) (lay N a) := by
  unfold lay
  cases MDGrid.lookup N (atBlock N a) with
  | none => exact moved_chain _ (plain_good N _).1
  | some x => exact splice_link _ _ _

theorem lay_fresh (a : Rail T C) : Fresh (lay N a).cells := by
  unfold lay
  cases MDGrid.lookup N (atBlock N a) with
  | none =>
    change Fresh (MDGrid.install _ _).cells
    rw [installed]
    exact moved_fresh _ (plain_good N a).2.1
  | some x =>
    simp only [splice_cells]
    exact moved_fresh _ (Patch.flank_fresh _)

theorem lay_here (m : v ∈ (lay N a).cells) : here (atBlock N a) v := by
  unfold lay at m
  cases h : MDGrid.lookup N (atBlock N a) with
  | none =>
    rw [h] at m
    simp only [Rope.cells,installed] at m
    obtain ⟨p,k,rfl⟩ := List.mem_map.mp m
    exact here_moved (fixing_base N _) ((plain_good N a).2.2 _ k)
  | some x =>
    rw [h] at m
    simp only [splice_cells] at m
    obtain ⟨p,k,rfl⟩ := List.mem_map.mp m
    rw [(lookup_yes N).mp h]
    exact here_moved (m:=crossMount N x) rfl (Patch.flank_box k)

theorem lay_fit (h : Legal N a) (m : v ∈ (lay N a).cells) : below (side N) v := by
  obtain ⟨s,t⟩ := bound N h
  apply here_fits (lay_here N m) s t
  intro zero
  have nil : MDGrid.lookup N (atBlock N a) = none := by
    cases eq : MDGrid.lookup N (atBlock N a) with
    | none => rfl
    | some x =>
      rw [(lookup_yes N).mp eq] at zero
      exact False.elim ((Nat.ne_of_gt (block_pos N x)) zero)

  obtain ⟨e,k,rfl,eq,fl⟩ := zero_v N h zero
  rw [lay,nil] at m
  simp only [Rope.cells,installed] at m
  obtain ⟨p,t,rfl⟩ := List.mem_map.mp m
  have a := Patch.incoming_edge _ _ t
  have f : west N e=true := by cases g : west N e <;> simp_all
  simp [fixing,MDVisit.Mount.atCell,center,eq,f]
  omega

theorem lay_avoid (m : v ∈ (lay N a).cells) (k : v ∈ xcore N x) : False := by
  have e := here_unique (lay_here N m) (core_here N k)
  simp only [lay,(lookup_yes N).mpr e,splice_cells] at m
  obtain ⟨p,t,rfl⟩ := List.mem_map.mp m
  obtain ⟨q,w,eq⟩ := List.mem_map.mp k
  exact Patch.flank_clear t (place_inj _ eq ▸ w)

theorem lay_only (ha : Legal N a) (hb : Legal N b)
    (m : v ∈ (lay N a).cells) (n : v ∈ (lay N b).cells) : a=b := by
  apply Classical.byContradiction
  intro ne
  have same := here_unique (lay_here N m) (lay_here N n)
  obtain ⟨x,e,no⟩ := meeting N ha hb same ne
  simp only [lay,(lookup_yes N).mpr e,splice_cells] at m
  simp only [lay,(lookup_yes N).mpr (same.symm.trans e),splice_cells] at n
  obtain ⟨p,t,rfl⟩ := List.mem_map.mp m
  obtain ⟨q,w,eq⟩ := List.mem_map.mp n
  exact no (Patch.flank_unique t (place_inj _ eq ▸ w))

theorem lay_seat (x : Crossing N) (b : Bool) : (x,b) ∈ (lay N (seat N x b)).marks := by
  have vt : (seat N x b).vertical=b := by cases b <;> rfl
  simp [lay,pickup,splice,Rope.marks,vt]

end Rail
end MDGrid

