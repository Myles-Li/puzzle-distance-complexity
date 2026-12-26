-- SPDX-License-Identifier: MIT
-- 共有 t 带，每带 k 个入口。实际使用的入口是惟一付出额外两步的牌，初终局和总长均相同。
import PayerSplice
open ClearRows
namespace Geo.Comb
open Nest
variable {n q k h t : Nat}

def label (n : Nat) (u : Fin (t*k)) := gateAt n (u.val/k) (u.val%k)

theorem label_unique (n : Nat) (u v : Fin (t*k)) (eq : label n u=label n v) : u=v := by
  have pair : port (u.val/k) (u.val%k)=port (v.val/k) (v.val%k) := actual_inj eq
  simp only [port,Prod.mk.injEq] at pair
  have a : u.val/k=v.val/k := by omega
  have b : u.val%k=v.val%k := by omega
  apply Fin.ext
  exact (Nat.mod_add_div u.val k).symm.trans (by rw [a,b,Nat.mod_add_div])

def gate (room : Room n k h (edge q)) (r : Road n k h (edge q)) (l : Loom n k h) :
    LocalGate n q ((h+1)*k) where
  region := region n k h
  valid := fun _ on => region_valid room on
  send := send r l
  fence := by
    intro u v out on adj
    rw [send_in r l on]
    exact l.fence out adj
  sealed := by
    intro v on
    rw [send_in r l on]
    exact l.net_in on
  altered := by
    have pos := room.enough
    have mem : region n k h (corner n 0 0) := by
      simp only [region,corner,local_actual,zone,lower]
      omega
    refine ⟨_,mem,?_⟩
    rw [send_in r l mem,l.net_moves (Nat.zero_le _) pos]
    change above n 0 0≠corner n 0 0
    intro eq
    have diff : east 0 0=lower 0 0 := actual_inj eq
    contradiction
  port := label n
  legal := by
    intro u
    exact gate_inside (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul room.enough).mpr u.isLt))
      (Nat.mod_lt _ room.enough)
  unique := label_unique n
  fixed := by
    intro u
    have mem : region n k h (label n u) :=
      gate_inside (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul room.enough).mpr u.isLt))
        (Nat.mod_lt _ room.enough)
    rw [send_in r l mem,label,l.net_fixes]
  motion := by
    intro u
    have hj := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul room.enough).mpr u.isLt)
    have hi := Nat.mod_lt u.val room.enough
    obtain ⟨d,hd,atP⟩ := r.access hj hi
    exact ⟨corner n (u.val/k) (u.val%k),first r (u.val/k) (u.val%k) d,
      last r l (u.val/k) (u.val%k) d,active r room hj hi hd atP,
      return_to_road r l room hj hi hd atP,gate_left r hj hi hd,bill r l room hj hi hd atP⟩

theorem exists_gate (pos : 0<t) (lo : 1≤k) (width : 4*k+8≤n) (height : 8*t+1+8*q≤n) :
    Nonempty (LocalGate n q (t*k)) := by
  cases t with
  | zero => omega
  | succ h =>
    have room : Room n k h (edge q) := ⟨lo,width,by unfold edge;omega,by unfold edge;omega⟩
    obtain ⟨r⟩ := road_available room
    obtain ⟨l⟩ := loom_available room
    exact ⟨gate room r l⟩

def capacity (n q : Nat) := ((n-(1+8*q))/8)*((n-8)/4)

theorem large (lo : 2≤q) (wide : 256*q≤n) : Nonempty (LocalGate n q (capacity n q)) :=
  exists_gate (by omega) (by omega) (by omega) (by omega)

theorem quadratic (lo : 2≤q) (wide : 256*q≤n) : n*n≤35*capacity n q ∧ 32*capacity n q≤n*n := by
  unfold capacity
  have a : 5*n≤42*((n-(1+8*q))/8) := by omega
  have b : 6*n≤25*((n-8)/4) := by omega
  have c : 8*((n-(1+8*q))/8)≤n := by omega
  have d : 4*((n-8)/4)≤n := by omega
  have loBound := Nat.mul_le_mul a b
  have hiBound := Nat.mul_le_mul c d
  rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm 42] at loBound
  rw [Nat.mul_mul_mul_comm] at hiBound
  omega

#print axioms label_unique
#print axioms gate
#print axioms exists_gate
#print axioms large
#print axioms quadratic
end Geo.Comb
