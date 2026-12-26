-- SPDX-License-Identifier: MIT
-- 按原点、逻辑顶点、弧内点三组枚举，每个格点至多一次。
import RibbonCount
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
namespace RibbonLayout.Drawing
open TileCharge DirectedTRVB DirectedTRVB.Cubic
variable {W A B : Type} {m : Int} {d : Digraph W} {a : Drawing W} {z : Cell}

def mids (p : Path) : List Cell :=
  (indices (p.len-1)).map (fun i => p.pos (i+1))
def interiorCells (a : Drawing W) (ls : List (Link W)) : List Cell :=
  gather (fun e => mids (a.edge e)) ls
def occupied (a : Drawing W) (u : Enum W) : List Cell :=
  origin :: (((points u).seq.map a.loc) ++ interiorCells a (links u).seq)

theorem mids_len (p : Path) : (mids p).length=p.len-1 := by
  simp [mids,indices_len]

theorem mids_interior {p : Path} (h : z∈mids p) : p.Interior z := by
  obtain ⟨i,hi,e⟩ := List.mem_map.mp h
  have := indices_mem.mp hi
  exact ⟨i+1,by omega,by omega,e⟩

theorem mids_apart {p : Path} (h : p.Simple) : Apart (mids p) := by
  apply apart_image (indices_clean _)
  intro i hi j hj eq
  have u := indices_mem.mp hi
  have v := indices_mem.mp hj
  have := h.inj (i+1) (j+1) (by omega) (by omega) eq
  omega

theorem interior_has {p : Path} (h : p.Interior z) : p.Has z := by
  obtain ⟨i,_,hi,e⟩ := h
  exact ⟨i,Nat.le_of_lt hi,e⟩

theorem interior_not_end {p : Path} (s : p.Simple) (h : p.Interior z) : ¬ p.End z := by
  obtain ⟨i,lo,hi,rfl⟩ := h
  rintro (e|e)
  · have := s.inj i 0 (by omega) (by omega) e
    omega
  have := s.inj i p.len (by omega) (by omega) e
  omega

theorem Valid.interior_clean (v : a.Valid d m) {ls : List (Link W)} (clean : Apart ls) :
    Apart (interiorCells a ls) := by
  induction ls with
  | nil => exact True.intro
  | cons e ls ih =>
    obtain ⟨neq,rest⟩ := clean
    apply apart_join (mids_apart (v.simple e)) (ih rest)
    intro x hx dup
    obtain ⟨f,hf,hfx⟩ := mem_gather.mp dup
    have eh := mids_interior hx
    have fh := mids_interior hfx
    have meet := v.meet e f _ (interior_has eh) (interior_has fh) (fun h => neq (h ▸ hf))
    exact interior_not_end (v.simple e) eh meet.1

theorem Valid.occupied_clean (v : a.Valid d m) (u : Enum W) :
    Apart (occupied a u) := by
  constructor
  · intro dup
    rcases mem_plus.mp dup with vertex|mid
    · obtain ⟨w,_,hw⟩ := List.mem_map.mp vertex
      exact v.off w hw
    obtain ⟨e,_,he⟩ := mem_gather.mp mid
    exact (v.inner e _ (mids_interior he)).1 rfl
  have diff := apart_image (points u).clean a.loc (fun x _ y _ => v.unique x y)
  apply apart_join diff (v.interior_clean (links u).clean)
  intro x vertex mid
  obtain ⟨w,_,hw⟩ := List.mem_map.mp vertex
  obtain ⟨e,_,he⟩ := mem_gather.mp mid
  exact (v.inner e x (mids_interior he)).2 w hw.symm

theorem Valid.occupied_bound (v : a.Valid d m) (u : Enum W) :
    ∀ p∈occupied a u, InBox m p := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl|h
  · exact v.bounds (.rigid none) origin ⟨0,Nat.zero_le _,v.head _⟩
  rcases mem_plus.mp h with vertex|mid
  · obtain ⟨w,_,rfl⟩ := List.mem_map.mp vertex
    exact v.vertices w
  obtain ⟨e,_,he⟩ := mem_gather.mp mid
  exact v.bounds e p (interior_has (mids_interior he))

theorem Valid.occupied_le (v : a.Valid d m) (u : Enum W) :
    (occupied a u).length≤m.toNat*m.toNat :=
  area_le (v.occupied_clean u) (v.occupied_bound u)

end RibbonLayout.Drawing
#print axioms RibbonLayout.Drawing.Valid.occupied_le
