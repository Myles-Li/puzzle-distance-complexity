-- SPDX-License-Identifier: MIT
-- 总弧长等于所占格点数加原索引集大小。仅需有效图，无须额外长度假定。
import RibbonOccupied
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
namespace RibbonLayout.Drawing
open TileCharge DirectedTRVB DirectedTRVB.Cubic
variable {W A B : Type} {m : Int} {d : Digraph W} {a : Drawing W} {z : Cell}

def arcSum (a : Drawing W) : List (Link W) → Nat
  | [] => 0
  | e::es => (a.edge e).len + arcSum a es

def totalLength (a : Drawing W) (u : Enum W) : Nat :=
  arcSum a (links u).seq

theorem Valid.interior_count (v : a.Valid d m) (ls : List (Link W)) :
    (interiorCells a ls).length + ls.length = arcSum a ls := by
  induction ls with
  | nil => rfl
  | cons e ls ih =>
    have := (v.simple e).pos
    change (mids (a.edge e) ++ interiorCells a ls).length + (e::ls).length = _
    rw [List.length_append,mids_len,List.length_cons,arcSum]
    omega

theorem Valid.occupied_total (v : a.Valid d m) (u : Enum W) :
    (occupied a u).length + u.seq.length = totalLength a u := by
  have h := v.interior_count (links u).seq
  rw [edge_count] at h
  simp only [occupied,List.length_cons,List.length_append,List.length_map,point_count,totalLength]
  omega

theorem Valid.arcSum_min (v : a.Valid d m) (ls : List (Link W)) :
    ls.length ≤ arcSum a ls := by
  have := v.interior_count ls
  omega

theorem Valid.edge_min_sum (v : a.Valid d m) (e : Link W) {ls : List (Link W)}
    (h : e∈ls) : (a.edge e).len + ls.length ≤ arcSum a ls+1 := by
  induction ls with
  | nil => cases h
  | cons f ls ih =>
    rw [List.length_cons,arcSum]
    rcases List.mem_cons.mp h with rfl|h
    · have := v.arcSum_min ls
      omega
    have := ih h
    have := (v.simple f).pos
    omega

theorem Valid.packing (v : a.Valid d m) (u : Enum W) :
    3*(u.seq.length+1) ≤ totalLength a u ∧
    totalLength a u ≤ m.toNat*m.toNat + u.seq.length ∧
    2*u.seq.length+3 ≤ m.toNat*m.toNat ∧
    2*totalLength a u+3 ≤ 3*(m.toNat*m.toNat) := by
  have lo := v.arcSum_min (links u).seq
  rw [edge_count] at lo
  have hi := v.occupied_le u
  have eq := v.occupied_total u
  unfold totalLength at *
  omega

theorem Valid.total_bound (v : a.Valid d m) (u : Enum W) :
    totalLength a u ≤ 2*m.toNat*m.toNat := by
  rw [Nat.mul_assoc]
  have := (v.packing u).2.2.2
  omega

theorem Valid.path_bound (v : a.Valid d m) (u : Enum W) (e : Link W) :
    (a.edge e).len + 2*(u.seq.length+1) ≤ m.toNat*m.toNat := by
  have bound := v.edge_min_sum e ((links u).every e)
  rw [edge_count] at bound
  have hi := (v.packing u).2.1
  unfold totalLength at hi
  omega

end RibbonLayout.Drawing
#print axioms RibbonLayout.Drawing.Valid.occupied_total
#print axioms RibbonLayout.Drawing.Valid.packing
#print axioms RibbonLayout.Drawing.Valid.total_bound
#print axioms RibbonLayout.Drawing.Valid.path_bound
