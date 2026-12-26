-- SPDX-License-Identifier: MIT
-- 对任意正有理数精确比较，始终只附带比阈值多两步的解。比较值与实际最优值最多差两步。
import TuneCalibrate
namespace MDFlow.Input.Tune
open ClearRows Parking OptimalSearch Belt.Reversed MDPad MDStair
set_option maxHeartbeats 1650000
set_option maxRecDepth 4000

theorem mass_le {k : Nat} (L : Line k) : L.M≤2*(L.side*L.side) := by
  have h (l : List (Number L.side)) :
      total (l.map (Geo.weight (rowGoal L.side) L.board))≤2*l.length := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons i l ih =>
      rw [List.map_cons,total,List.length_cons]
      have q := L.facts.2.2.1 i
      omega
  have m := h (Belt.indices (L.side*L.side-1))
  rw [size_indices] at m
  exact Nat.le_trans m (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

theorem frame_match {a b H : Nat} (p : 0<a) (d : 0<b) (s : 0<H) :
    a*(2*(b*H+0))/b=2*(a*H-1+1) := by
  rw [Nat.sub_add_cancel (Nat.mul_pos p s),Nat.add_zero,Nat.mul_left_comm a 2,
      Nat.mul_comm b H,←Nat.mul_assoc a,←Nat.mul_assoc 2,Nat.mul_div_cancel _ d]

theorem snake_match {a b q H : Nat} (p : 0<a) (s : 0<H) (d : 0<q)
    (small : 16*a≤b) (eq : q+2*a=b) :
    let t := a*H-1
    let S := 2*(q*H+2)
    28*t≤S ∧ a*(S+4*t)/b=2*(t+1) := by
  let t := a*H-1
  have e : t+1=a*H := Nat.sub_add_cancel (Nat.mul_pos p s)
  dsimp only
  constructor
  · have low := Nat.mul_le_mul_right H (show 14*a≤q by omega)
    rw [Nat.mul_assoc] at low
    omega
  rw [show 2*(q*H+2)+4*(a*H-1)=2*(b*H) by
        rw [← eq,Nat.add_mul,Nat.mul_assoc 2 a]; omega]
  exact frame_match p (by omega) s

variable {f g : Raw} (hf : Three f) (hg : Three g)
def wide (a b : Nat) := (line hf hg b 0).frame (a*blocks f g b 0-1)

theorem percentage (a b : Nat) (p : 0<a) (d : 0<b) :
    test f g (wide hf hg a b) a b := by
  let L := line hf hg b 0
  obtain ⟨m,g⟩ := L.price_frame (a*blocks f g b 0-1)
  apply coded hf hg g
  rw [m,amount _ _ _ _ d (by decide)]
  exact frame_match p d (Nat.succ_pos _)

def size (f g : Raw) (q : Nat) := 4*pitch f g q+1
theorem line_size (q r : Nat) : (line hf hg q r).side=size f g q := rfl

theorem wide_size (a b : Nat) (d : 0<b) :
    let n := size f g b
    (wide hf hg a b).n≤n+a*(n*n) := by
  have h := mass_le (line hf hg b 0)
  rw [amount _ _ _ _ d (by decide),line_size] at h
  have s := Nat.mul_le_mul_right (blocks f g b 0) d
  rw [Nat.one_mul] at s
  apply Nat.add_le_add_left
  exact Nat.le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_left a (by omega))

def laps (f g : Raw) (q : Nat) := Pair.part q (size f g q)+blocks f g q 2
theorem laps_pos (f g : Raw) (q : Nat) : 0<laps f g q := by
  exact Nat.lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_add_left _ _)
theorem ring_total (q : Nat) (d : 0<q) :
    Snake.price (Pair.target q (line hf hg q 2).side)+(line hf hg q 2).M =
      2*(q*laps f g q+2) := by
  have big : 0<size f g q := Nat.succ_pos _
  rw [amount _ _ _ _ d (by decide),line_size,Pair.part_even d big,laps,
      Nat.mul_add q, Nat.add_assoc]
  rw [Nat.mul_add 2 (q*Pair.part _ _),←Nat.mul_assoc]

theorem room {a b q : Nat} (p : 0<a) (d : 0<q) (small : 16*a≤b) (eq : q+2*a=b) :
    let L := line hf hg q 2
    let N := Pair.target q L.side
    64≤N ∧ 4*L.side≤N ∧ 256*(a*laps f g q-1)≤N*N := by
  let L := line hf hg q 2
  have bound := L.space
  have dims := Pair.target_size (n:=L.side) d (by omega)
  have cap := Pair.capacity dims.1 dims.2 (mass_le L)
  rw [ring_total _ _ _ d] at cap
  have need := (snake_match p (laps_pos f g q) d small eq).1
  change 28*(a*laps f g q-1)≤2*(q*laps f g q+2) at need
  change 64≤Pair.target q L.side ∧ 4*L.side≤Pair.target q L.side ∧
    256*(a*laps f g q-1)≤Pair.target q L.side*Pair.target q L.side
  omega

def folded {a b q : Nat} (p : 0<a) (d : 0<q) (small : 16*a≤b) (eq : q+2*a=b) :
    (line hf hg q 2).Expansion :=
  let h := room hf hg p d small eq
  ⟨_,_,h.1,h.2.1,h.2.2⟩

def compact (a b : Nat) (p : 0<a) (small : 16*a≤b) :=
  (folded hf hg p (by omega : 0<b-2*a) small (by omega)).print

theorem relative (a b : Nat) (p : 0<a) (small : 16*a≤b) :
    test f g (compact hf hg a b p small) a b := by
  have d : 0<b-2*a := by omega
  have eq : b-2*a+2*a=b := by omega
  let E := folded hf hg p d small eq
  obtain ⟨m,z⟩ := E.price
  apply coded hf hg z
  rw [m]
  change a*(Snake.price (Pair.target (b-2*a) (line hf hg (b-2*a) 2).side)+
    (line hf hg (b-2*a) 2).M+4*(a*laps f g (b-2*a)-1))/b=2*(a*laps f g (b-2*a)-1+1)
  rw [ring_total _ _ _ d]
  exact (snake_match p (laps_pos f g _) d small eq).2

theorem compact_size (a b : Nat) (p : 0<a) (small : 16*a≤b) :
    (compact hf hg a b p small).n=140*((b-2*a)*size f g (b-2*a))-3 := rfl

#print axioms percentage
#print axioms wide_size
#print axioms relative
#print axioms compact_size
end MDFlow.Input.Tune
