-- SPDX-License-Identifier: MIT
-- 每个不在带最右端的候选入口都有一份横向两步捷径证书。
import PayerPause
import PayerInvoice
open ClearRows Parking OptimalSearch OptimalSearch.Sliding Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Comb
open Payer Axis Nest
variable {n q k h j i : Nat} {f g t : Flow}
  {room : Room n k h (edge q)} {r : Road n k h (edge q)} {l : Loom n k h}

theorem port_exists (room : Room n k h (edge q)) (r : Road n k h (edge q))
    (l : Loom n k h) (hj : j≤h) (hi : i<k) :
    ∃ id, (gate room r l).port id=gateAt n j i := by
  have bound := Nat.mul_le_mul_right k (Nat.succ_le_succ hj)
  rw [Nat.succ_mul j] at bound
  change j*k+k≤(h+1)*k at bound
  let id : Fin ((h+1)*k) := ⟨i+j*k,by omega⟩
  refine ⟨id,?_⟩
  change gateAt n ((i+j*k)/k) ((i+j*k)%k)=_
  rw [Nat.add_mul_div_right _ _ room.enough,Nat.div_eq_of_lt hi,Nat.zero_add,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hi]

theorem expose (peaks : Teeth l) (hj : j≤h) (hi : i+1<k)
    (seal : Sealed (edge q) t) (metric : Metric t) (eq : compose f g=t)
    (upper : Sound n (edge q,1) (1,1) f) (last : Sound n (1,1) (edge q,3) g)
    (frozen : Above (edge q) f)
    (route : Route n ((gate room r l).board (edge q,3) t) ((gate room r l).board (1,1) f)) :
    Vault n ((gate room r l).board (1,1) f) (window n j i) := by
  let G := gate room r l
  have pos : 0<n := by have := room.left;omega
  obtain ⟨id,index⟩ := port_exists room r l hj (by omega : i<k)
  obtain ⟨α,home⟩ := (goal_full pos).2 _ (G.valid _ (G.legal id)).1 (G.valid _ (G.legal id)).2.1
  obtain ⟨d,hd,atP⟩ := r.access hj (by omega : i<k)
  obtain ⟨a,p⟩ := peaks.find hj hi
  have enter : G.Inlet id (compose (compose (till r l j i d a) (l.p.descent a 4))
      (afterPeak r l j i d)) := by
    rw [p.whole]
    intro v
    rw [show G.port id=gateAt n j i from index]
    exact bill r l room hj (by omega) hd atP v
  obtain ⟨x,y,step⟩ := legs pos enter home seal metric eq
    (p.till_sound room hj hi hd atP) p.through (afterPeak_sound l room hj hi hd atP)
    upper last route
  have cut : Pause r l j i d a x y :=
    ⟨room,hj,hi,hd,p,step.left,step.right,step.atX,step.atY,step.before,step.after⟩
  have keep : G.Frozen f := fun v m => frozen v (Int.le_of_lt (G.valid v m).2.2)
  obtain ⟨a',b',c',u,v,w,cost⟩ := step.paths
  have pin : (rowGoal n).1 α=gateAt n j i := home.trans index
  refine ⟨x,y,_,α,a',b',c',cut.shortcut,by rw [pin];exact gate_mem _ _ _,
    G.rest keep _ home,?_,u,v,w,cost⟩
  rw [step.before,pin,p.lifted hj hi hd]
  simp [foot,gateAt,actual,floor,port]

def windows (n : Nat) (w : Fin ((h+1)*(k-1))) :=
  window n (w.val/(k-1)) (w.val%(k-1))

theorem windows_separate (n k h : Nat) : ApartWindows (windows (k:=k) (h:=h) n) := by
  intro i j v hit here
  obtain ⟨row,col⟩ := window_unique hit here
  apply Fin.ext
  exact (Nat.mod_add_div i.val (k-1)).symm.trans (by rw [row,col,Nat.mod_add_div])

theorem doors (peaks : Teeth l) (enough : 2≤k)
    (seal : Sealed (edge q) t) (metric : Metric t) (eq : compose f g=t)
    (upper : Sound n (edge q,1) (1,1) f) (last : Sound n (1,1) (edge q,3) g)
    (frozen : Above (edge q) f)
    (route : Route n ((gate room r l).board (edge q,3) t) ((gate room r l).board (1,1) f)) :
    Doors n ((h+1)*(k-1)) ((gate room r l).board (1,1) f) := by
  refine ⟨_,windows_separate n k h,?_⟩
  intro w
  have non : 0<k-1 := by omega
  have hj := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul non).mpr w.isLt)
  have hi := Nat.mod_lt w.val non
  exact expose (i:=w.val%(k-1)) peaks hj (by omega) seal metric eq upper last frozen route

#print axioms port_exists
#print axioms expose
#print axioms windows_separate
#print axioms doors

-- MARKER
end Geo.Comb
