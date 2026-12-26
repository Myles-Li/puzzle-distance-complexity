-- SPDX-License-Identifier: MIT
import SiteLegs
/-!
强制弧上传递四条线路。沿路每个位置都用 k 作为本地线号，
出口在第 k 口，入口在倒数第 k 口。两端也使用同一约定。
-/
namespace Tiles.Job
open Coarse TileCharge Blocks DirectedTRVB Cubic RibbonLayout Mosaic
open Face (side rev)
variable {W : Type} [DecidableEq W] (j : Job W)

def railPath (v : V W) := j.a.edge (.rigid v)

theorem bus_start (v : V W) : (j.railPath v).pos 0=j.a.beginAt (.rigid v) :=
  j.good.head _
theorem bus_end (v : V W) :
    (j.railPath v).pos (j.railPath v).len=j.a.loc (v,true) := j.good.tail _

theorem bus_color {v : V W} {i : Nat} (h : i≤(j.railPath v).len) (k : Fin 4) :
    j.picture.tint ((j.railPath v).pos i) k.val=j.rColor v k.val := by
  by_cases a : i=0
  · subst i
    rw [j.bus_start]
    cases v with
    | none => exact congrFun j.dyeBase _
    | some w =>
      change j.picture.tint (j.a.loc (some w,false)) _ = _
      rw [j.dyeNode]
      rcases qfour k with rfl|rfl|rfl|rfl <;> rfl
  by_cases b : i=(j.railPath v).len
  · subst i
    rw [j.bus_end,j.dyeNode]
    cases v <;> rcases qfour k with rfl|rfl|rfl|rfl <;> rfl
  have e : i<(j.a.edge (.rigid v)).len := Nat.lt_of_le_of_ne h b
  exact congrFun (j.dyeRelay (Nat.pos_of_ne_zero a) e) _

theorem four_go (f : Face) (k : Fin 4) :
    (f.socket k,k.val) ∈ four f 0 1 2 3 := by
  rcases qfour k with rfl|rfl|rfl|rfl
  · exact List.Mem.head _
  · exact List.Mem.tail _ (List.Mem.head _)
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
theorem four_back (f : Face) (k : Fin 4) :
    (f.socket (rev k),k.val) ∈ four f 3 2 1 0 := by
  rcases qfour k with rfl|rfl|rfl|rfl
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  · exact List.Mem.tail _ (List.Mem.head _)
  · exact List.Mem.head _

theorem start_port (v : V W) (k : Fin 4) :
    j.picture.pass (j.a.beginAt (.rigid v)) ((j.rigidSide v false).socket k) k.val := by
  unfold pass
  cases v with
  | none =>
    change _∈(j.picture.tile source).exits
    rw [j.atBase,j.rootSides.2.2.2]
    exact four_go _ _
  | some w =>
    change _∈(j.picture.tile (j.a.loc (some w,false))).exits
    rw [j.atNode]
    exact (Chart.inAppend _ _ _).mpr (.inl ((Chart.inAppend _ _ _).mpr (.inl (four_go _ _))))

theorem end_port (v : V W) (k : Fin 4) :
    j.picture.pass (j.a.loc (v,true)) ((j.rigidSide v true).socket (rev k)) k.val := by
  unfold pass
  rw [j.atNode]
  cases v with
  | none =>
    rw [j.rootSides.1]
    exact (Chart.inAppend _ _ _).mpr (.inl ((Chart.inAppend _ _ _).mpr (.inl (four_back _ _))))
  | some w =>
    exact (Chart.inAppend _ _ _).mpr (.inl ((Chart.inAppend _ _ _).mpr (.inl (four_back _ _))))

theorem bus_front {v : V W} {i : Nat} (h : i<(j.railPath v).len) (k : Fin 4) :
    j.picture.pass ((j.railPath v).pos i) ((j.far (.rigid v) i).socket k) k.val := by
  by_cases p : i=0
  · subst i
    have e : j.far (.rigid v) 0=j.rigidSide v false := by
      change side ((j.railPath v).pos 0) (j.railPath v).first=_
      rw [j.bus_start]
      rfl
    rw [j.bus_start,e]
    exact j.start_port v k
  unfold pass railPath
  rw [j.atRelay (Nat.pos_of_ne_zero p) (show i<(j.a.edge (.rigid v)).len from h)]
  exact (Chart.inAppend _ _ _).mpr (.inl (four_go _ _))

theorem bus_rear {v : V W} {i : Nat} (p : 0<i) (h : i≤(j.railPath v).len) (k : Fin 4) :
    j.picture.pass ((j.railPath v).pos i) ((j.near (.rigid v) i).socket (rev k)) k.val := by
  by_cases b : i=(j.railPath v).len
  · subst i
    have e : j.near (.rigid v) (j.railPath v).len=j.rigidSide v true := by
      change side ((j.railPath v).pos (j.railPath v).len) (j.railPath v).last=_
      rw [j.bus_end]
      rfl
    rw [j.bus_end,e]
    exact j.end_port v k
  unfold pass railPath
  have t : i<(j.a.edge (.rigid v)).len := Nat.lt_of_le_of_ne h b
  rw [j.atRelay p t]
  exact (Chart.inAppend _ _ _).mpr (.inr (four_back _ _))

theorem bus_seam {v : V W} {i : Nat} (h : i<(j.railPath v).len) (k : Fin 4) :
    j.picture.Seam ((j.railPath v).pos i,k.val) ((j.railPath v).pos (i+1),k.val)
      ((j.far (.rigid v) i).socket k) :=
  seam_step ((j.good.simple (.rigid v)).step i h) (j.bus_front h k)
    (j.bus_rear (Nat.succ_pos _) h k)
    ((j.bus_color (Nat.le_of_lt h) k).trans (j.bus_color h k).symm)

theorem bus_link {v : V W} {i : Nat} (h : i≤(j.railPath v).len) (k : Fin 4) :
    j.picture.Linked ((j.railPath v).pos i,k.val) (j.a.beginAt (.rigid v),k.val) := by
  induction i with
  | zero =>
    rw [j.bus_start]
    exact .refl _ _
  | succ i ih =>
    exact ((j.bus_seam h k).link j.checked).symm.trans (ih (Nat.le_of_lt h))

theorem bus_out {v : V W} {i : Nat} (h : i<(j.railPath v).len) :
    j.picture.done ((j.railPath v).pos i) (Blocks.four (j.far (.rigid v) i) 0 1 2 3) := by
  have e := fun k => (j.bus_seam h k).localFit.2
  exact done_four.mpr ⟨e 0,e 1,e 2,e 3⟩

theorem bus_in {v : V W} {i : Nat} (p : 0<i) (h : i≤(j.railPath v).len) :
    j.picture.done ((j.railPath v).pos i) (Blocks.four (j.near (.rigid v) i) 3 2 1 0) := by
  cases i with
  | zero => omega
  | succ i =>
    have e (k : Fin 4) := (j.bus_seam h k).symm.localFit.2
    have r : (j.far (.rigid v) i).opposite=j.near (.rigid v) (i+1) :=
      (Face.back ((j.good.simple (.rigid v)).step i h)).symm
    simp only [Face.across,r] at e
    exact done_four.mpr ⟨e 3,e 2,e 1,e 0⟩

theorem rigid_done (v : V W) (s : Bool) :
    j.picture.done (if s then j.a.loc (v,true) else j.a.beginAt (.rigid v))
      (socketBank (j.rigidSide v s) s) := by
  have p := (j.good.simple (.rigid v)).pos
  cases s
  · have z := j.bus_out (v:=v) (i:=0) p
    have u : j.far (.rigid v) 0=j.rigidSide v false := by
      change side ((j.railPath v).pos 0) (j.railPath v).first=_
      rw [j.bus_start]; rfl
    rw [j.bus_start,u] at z
    exact z
  · have z := j.bus_in (v:=v) (i:=(j.railPath v).len) p (Nat.le_refl _)
    have u : j.near (.rigid v) (j.railPath v).len=j.rigidSide v true := by
      change side ((j.railPath v).pos (j.railPath v).len) (j.railPath v).last=_
      rw [j.bus_end]; rfl
    rw [j.bus_end,u] at z
    exact z

#print axioms bus_link
#print axioms rigid_done
end Tiles.Job

