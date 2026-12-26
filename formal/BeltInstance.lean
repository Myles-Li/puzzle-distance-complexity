-- SPDX-License-Identifier: MIT
import BeltBands
import EndpointKey
import Start

/-!
显式一般起点。带数为 p，每带 q=⌊n/64⌋ 个槽。
其余引理不假定搜索程序、启发式或任何复杂性猜想。
-/
open ClearRows Parking OptimalSearch OptimalSearch.Sliding.Hard
namespace Belt

variable {n p t : Nat}

def tileset (n p : Nat) : Data (Tile n) where
  n := n
  k := (n:Int)/2
  goal := goal n p
  tiles := labels n
  nodup := labels_distinct n
  full := labels_mem
  L := 5*(n:Int)/8 + 1
  R := 5*(n:Int)/8 + 1 + 4*((n/64:Nat):Int)
  lr := by omega

def seed (n : Nat) := descend (start n) 1 2
def last (n p t : Nat) := ride (tileset n p) (seed n) 3 (n/64) p t

theorem solid (h : Size n p) : Solid n (start n) := by
  have := h.large
  exact ⟨start_ok (by omega),fun z hz ne => ⟨⟨z,hz,ne⟩,rfl⟩⟩

theorem to_seed (h : Size n p) : Paid (tileset n p) (start n) (seed n) 2 2 0 := by
  have := h.large
  exact down (solid h) rfl (show (1:Int)+↑(2:Nat)≤(n:Int) by omega)

theorem seed_blank (n : Nat) : (seed n).2=(3,1) := down_blank rfl 2

theorem prepare (h : Size n p) : Stack (tileset n p) (seed n) 3 (n/64) p := by
  intro j hj
  have big := h.large
  have few := h.bands
  have lane : Range (tileset n p) (3+3*j) (n/64) := by
    constructor <;> first | rfl | omega | simp only [tileset]; omega
  refine ⟨lane,ready_preserved lane (solid h) (to_seed h).solid rfl ?_ ?_⟩

  · intro i l r
    simp only [tileset,start] at l r ⊢
    have col : 5*(n:Int)/8+1≤i.val.2 ∧ i.val.2≤11*(n:Int)/16+1 := by omega
    constructor
    · intro row
      exact upper_lane h i hj (by omega) col
    · intro row
      have low := lower_lane h i hj (by omega) col
      omega
  · intro i r v _ _ ne e
    change (start n).1 i = (r,v) at e
    have c : ((start n).1 i).2 ≠ 1 := by rw [e]; simp; omega
    exact (down_fixed (start n) 1 2 i c).trans e

theorem run_bands (h : Size n p) (t : Nat) :
    Paid (tileset n p) (start n) (last n p t)
      (2+p*limit n (n/64)) (2+p*loss n (n/64)) (2*p) := by
  have a := to_seed h
  have b := ride_paid (k:=t) (prepare h) a.solid (seed_blank n)
  simpa only [Nat.zero_add] using a.trans b

theorem many (h : Size n p) (i j : Fin (fact (n/64)^p)) (e : last n p i = last n p j) :
    i=j :=
  Fin.ext (ride_inj (prepare h) (to_seed h).solid (seed_blank n) i.isLt j.isLt e)

def manhattan (n p : Nat) :=
  total ((labels n).map (mdV (start n) (goal n p))) +
  total ((labels n).map (mdH (start n) (goal n p)))

theorem initial_value (h : Size n p) :
    pot (tileset n p) (start n) = manhattan n p := by
  have eq : baseV ((n:Int)/2) (start n) (goal n p) = mdV (start n) (goal n p) := by
    funext i
    have side := OptimalSearch.Sliding.Hard.cross h i
    unfold baseV mdV
    omega
  unfold pot manhattan
  simp only [tileset,eq]

theorem width (h : Size n p) (t : Nat) (i : Tile n) :
    (n:Int) ≤ 32*(budgetH (last n p t) (goal n p) i:Int) := by
  have orig := horizontal h i
  have step := (run_bands h t).width i
  have shrunk := (flatten_lip (tileset n p) ((start n).1 i).2 ((last n p t).1 i).2).2
  have gap : (tileset n p).R - (tileset n p).L = 4*((n/64:Nat):Int) := by
    simp [tileset]; omega
  rw [gap] at shrunk
  have few := h.bands
  unfold budgetH at *
  omega

theorem cost_loss (h : Size n p) (pos : 0<p) :
    2 + p * loss n (n/64) ≤ 4*p*n := by
  have big := h.large
  have max : loss n (n/64)+2 ≤ 4*n := by unfold loss; omega
  have w := Nat.mul_le_mul_left p max
  rw [Nat.mul_add,← Nat.mul_assoc p 4, Nat.mul_comm p 4] at w
  omega

def timeMax (n p : Nat) := 2+p*limit n (n/64)

theorem time_up (h : Size n p) (pos : 0<p) : 4096*timeMax n p ≤ n*n*n := by
  have big := h.large
  have u : 4*(n/64) ≤ n := by omega
  have v : 2*n+3 ≤ 3*n := by omega
  have m := Nat.mul_le_mul u v
  rw [Nat.mul_assoc 4,← Nat.mul_assoc n 3,Nat.mul_comm n 3,Nat.mul_assoc 3] at m
  have d : 32*n ≤ n*n := Nat.mul_le_mul_right n (by omega)
  have total : limit n (n/64) + 2 ≤ n*n := by unfold limit time; omega
  have all := Nat.mul_le_mul h.bands total
  rw [Nat.mul_assoc 4096,Nat.mul_add,← Nat.mul_assoc n] at all
  unfold timeMax
  omega

#print axioms many
#print axioms time_up
end Belt

