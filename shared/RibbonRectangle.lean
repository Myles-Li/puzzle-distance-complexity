-- SPDX-License-Identifier: MIT
-- 保留窄长方框的横纵尺寸，避免把实际面积估计成最大边长的平方。
import RibbonLength
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
namespace RibbonLayout.Drawing
open TileCharge DirectedTRVB DirectedTRVB.Cubic
variable {W A B : Type} {m : Int} {d : Digraph W} {a : Drawing W} {z : Cell}

def rectangle (w h : Nat) : List Cell :=
  gather (fun x : Nat => (indices h).map (fun y : Nat => ((x:Int),(y:Int)))) (indices w)

theorem rectangle_len (w h : Nat) : (rectangle w h).length=w*h := by
  unfold rectangle
  rw [len_gather (n:=h) _ (fun x => by simp [indices_len]),indices_len,Nat.mul_comm]

def Narrow (a : Drawing W) (w : Nat) : Prop :=
  (∀ v, (a.loc v).1<(w:Int)) ∧ (∀ e p, (a.edge e).Has p → p.1<(w:Int))

theorem rectangle_mem {p : Cell} {w : Nat} (h : InBox m p) (t : p.1<(w:Int)) :
    p∈rectangle w m.toNat := by
  obtain ⟨hx,lx,hy,ly⟩ := h
  have em := Int.toNat_of_nonneg (show 0≤m by omega)
  have ex := Int.toNat_of_nonneg hx
  have ey := Int.toNat_of_nonneg hy
  unfold rectangle
  apply mem_gather.mpr
  refine ⟨p.1.toNat,indices_mem.mpr (by omega),?_⟩
  apply List.mem_map.mpr
  exact ⟨p.2.toNat,indices_mem.mpr (by omega),Prod.ext ex ey⟩

theorem Valid.narrow_area (v : a.Valid d m) (u : Enum W) {w : Nat}
    (width : a.Narrow w) : (occupied a u).length≤w*m.toNat := by
  rw [← rectangle_len]
  apply within_count (v.occupied_clean u)
  intro p hp
  apply rectangle_mem (v.occupied_bound u p hp)
  rcases List.mem_cons.mp hp with rfl|h
  · exact width.2 (.rigid none) origin ⟨0,Nat.zero_le _,v.head _⟩
  rcases mem_plus.mp h with vertex|mid
  · obtain ⟨x,_,rfl⟩ := List.mem_map.mp vertex
    exact width.1 x
  obtain ⟨e,_,he⟩ := mem_gather.mp mid
  exact width.2 e p (interior_has (mids_interior he))

theorem Valid.narrow_packing (v : a.Valid d m) (u : Enum W) {w : Nat}
    (width : a.Narrow w) : totalLength a u ≤ w*m.toNat + u.seq.length ∧
    2*u.seq.length+3 ≤ w*m.toNat ∧ 2*totalLength a u+3 ≤ 3*(w*m.toNat) := by
  have lo := (v.packing u).1
  have hi := v.narrow_area u width
  have eq := v.occupied_total u
  omega

end RibbonLayout.Drawing
#print axioms RibbonLayout.Drawing.Valid.narrow_packing
