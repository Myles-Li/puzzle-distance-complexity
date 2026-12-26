-- SPDX-License-Identifier: MIT
-- 使小比例精确阈值恒为偶数。选择 N=140x−3 使环长具有可控整除性。
import SnakeRepeat
import SnakeRatio
namespace MDFlow.Input.Pair
open ClearRows Parking OptimalSearch Belt.Reversed MDPad MDStair
set_option maxHeartbeats 1400000
set_option maxRecDepth 4500

def cut (x : Nat) := 140*x-3

theorem pattern {x : Nat} (hx : 0<x) :
    Snake.price (cut x)=14*x*(120*x+11) := by
  let r := Snake.rows (cut x)
  let s := Snake.cols (cut x)
  let L := 2*cut x-4+4*s
  have er : r+1=5*x := by dsimp only [r,Snake.rows,cut]; omega
  have es : s+1=14*x := by dsimp only [s,Snake.cols,cut]; omega
  have len : L+14=336*x := by dsimp only [L,cut]; omega
  have v : (r+1)*(L+14)=5*x*(336*x) := by rw [er,len]
  rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_comm r 14,
    Nat.mul_mul_mul_comm 5] at v
  change 4*cut x-2+r*L=_
  rw [Nat.mul_add (14*x),Nat.mul_mul_mul_comm 14,Nat.mul_right_comm 14]
  unfold cut at *
  omega

theorem score_le {k : Nat} (B : Batch k) : B.M≤2*(B.side*B.side) := by
  have h (l : List (Number B.side)) :
      total (l.map (Geo.weight (rowGoal B.side) B.board))≤2*l.length := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons i l ih =>
      rw [List.map_cons,total,List.length_cons]
      have q := B.result.short i
      omega
  have a := h (Belt.indices (B.side*B.side-1))
  rw [size_indices] at a
  exact Nat.le_trans a (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

def target (d n : Nat) := cut (d*n)
def part (d n : Nat) := 7*n*(120*(d*n)+11)

theorem target_size {d n : Nat} (p : 0<d) (h : 8≤n) :
    1024≤target d n ∧ 20*n≤target d n := by
  have q := Nat.mul_le_mul_right n p
  rw [Nat.one_mul] at q
  unfold target cut
  omega

theorem part_even {d n : Nat} (p : 0<d) (h : 0<n) :
    Snake.price (target d n)=2*d*part d n := by
  rw [target,pattern (Nat.mul_pos p h),part,← Nat.mul_assoc (2*d)]
  rw [Nat.mul_mul_mul_comm 2,Nat.mul_assoc 14]
theorem capacity {m N : Nat} (big : 1024≤N) (low : 20*m≤N) {A : Nat} (h : A≤2*(m*m)) :
    256*(Snake.price N+A)≤28*(N*N) := by
  have e := Snake.price_bound big
  have q := Nat.mul_le_mul low low
  rw [Nat.mul_mul_mul_comm 20] at q
  omega

theorem matching {S t a b d : Nat} (p : 0<a) (h : 16*a≤b) (d0 : d+2*a=b)
    (e : a*S=2*d*(t+b)) :
    28*t≤S ∧ a*(S+4*t)/b=2*(t+d) := by
  constructor
  · apply Nat.le_of_mul_le_mul_left _ p
    rw [← Nat.mul_assoc,Nat.mul_comm a 28,e]
    exact Nat.mul_le_mul (by omega) (by omega)
  have f : a*(S+4*t)=2*(t+d)*b := by
    rw [Nat.mul_add,e,Nat.mul_add (2*d),←Nat.mul_assoc a,Nat.mul_comm a 4,
      Nat.add_right_comm,←Nat.add_mul,show 2*d+4*a=2*b by omega,
      Nat.mul_right_comm 2 b t,←Nat.add_mul,←Nat.mul_add]
  rw [f,Nat.mul_div_cancel _ (by omega)]

variable {f g : Raw} (u : Three f) (v : Three g) {a b d : Nat}

def offset (u : Three f) (v : Three g) (a b d : Nat) (p : 0<d) :=
  a*(part d (copies u v d p).side+half u v d p)-b

theorem align (pa : 0<a) (h : 16*a≤b) (d0 : d+2*a=b) (p : 0<d) :
    let B := copies u v d p
    let S := Snake.price (target d B.side)+B.M
    let t := offset u v a b d p
    28*t≤S ∧ a*(S+4*t)/b=2*(t+d) := by
  let B := copies u v d p
  let m := B.side
  have wide : 4*(2*d)+8≤m := B.space
  have high : b≤a*(part d m+half u v d p) := by
    have w : 7*m≤part d m := by
      have z := Nat.mul_le_mul_left (7*m) (show 1≤120*(d*m)+11 from Nat.succ_pos _)
      simpa only [Nat.mul_one] using z
    have x := Nat.mul_le_mul_right (part d m+half u v d p) pa
    rw [Nat.one_mul] at x
    omega
  apply matching pa h d0
  rw [part_even p (show 0<m by omega),base_even,←Nat.mul_add,
      offset,Nat.sub_add_cancel high,Nat.mul_left_comm]

theorem spare (pa : 0<a) (h : 16*a≤b) (d0 : d+2*a=b) (p : 0<d) :
    let B := copies u v d p
    let N := target d B.side
    64≤N ∧ 4*B.side≤N ∧ 256*offset u v a b d p≤N*N := by
  let B := copies u v d p
  have small := B.space
  have dims := target_size (n:=B.side) p (by omega)
  have z := capacity dims.1 dims.2 (score_le B)
  have y : 28*offset u v a b d p≤Snake.price (target d B.side)+B.M :=
    (align u v pa h d0 p).1
  change 64≤target d B.side ∧ 4*B.side≤target d B.side ∧
    256*offset u v a b d p≤target d B.side*target d B.side
  omega

def sized (pa : 0<a) (h : 16*a≤b) (d0 : d+2*a=b) (p : 0<d) :
    (copies u v d p).Expansion :=
  let z := spare u v pa h d0 p
  ⟨_,_,z.1,z.2.1,z.2.2⟩

theorem coefficient (pa : 0<a) (h : 16*a≤b) (d0 : d+2*a=b) (p : 0<d) :
    let E := sized u v pa h d0 p
    a*E.sum/b=2*(E.t+d) := by
  let B := copies u v d p
  let E := sized u v pa h d0 p
  have ok : Snake.Fit B.side E.N := ⟨by have x := B.space; omega,E.big,E.small⟩
  have total := E.properties.2.2.2
  have eq : E.ring.cells.length+1=Snake.price E.N := Snake.cost ok
  change a*E.sum/b=2*(E.t+d)
  rw [total,eq,←Nat.add_assoc]
  exact (align u v pa h d0 p).2

def compact (a b : Nat) (pa : 0<a) (h : 16*a≤b) :=
  sized u v pa h (by omega : b-2*a+2*a=b) (by omega)

theorem relative (a b : Nat) (pa : 0<a) (h : 16*a≤b) :
    let E := compact u v a b pa h
    E.optimal (E.sum+a*E.sum/b) ↔ Sat f ∧ ¬Sat g := by
  let E := compact u v a b pa h
  have fee : a*E.sum/b=2*(E.t+(b-2*a)) :=
    coefficient u v pa h (by omega : b-2*a+2*a=b) (by omega)
  change E.optimal (E.sum+a*E.sum/b) ↔ _
  rw [fee]
  exact (E.exact_iff _).trans (difference u v (by omega))

#print axioms coefficient
#print axioms relative
end MDFlow.Input.Pair


