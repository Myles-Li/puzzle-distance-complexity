/-
SPDX-License-Identifier: MIT
在 u 个格子中至多取 k 个根。按最大根先后分块递推，基于该分块编码有序根集。
-/
import BasinWall
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin
set_option maxHeartbeats 1100000

def ball : Nat → Nat → Nat
  | 0,_ => 1
  | _+1,0 => 1
  | u+1,k+1 => ball u (k+1)+ball u k

theorem ball_zero (u : Nat) : ball u 0=1 := by cases u <;> rw [ball]

theorem ball_mono {u v : Nat} (k : Nat) (le : u≤v) : ball u k ≤ ball v k := by
  induction v with
  | zero => rw [show u=0 by omega]
              <;> exact Nat.le_refl _
  | succ v ih =>
    by_cases same : u=v+1
    · rw [same]
      exact Nat.le_refl _
    have prev := ih (by omega)
    cases k with
    | zero => rw [ball_zero,ball_zero]; exact Nat.le_refl _
    | succ k => rw [ball]; exact Nat.le_trans prev (Nat.le_add_right _ _)

theorem ball_pos (u k : Nat) : 0<ball u k := by
  have h := ball_mono k (Nat.zero_le u)
  rw [ball] at h
  exact h

namespace Ink
variable {n k u : Nat}

def idx (n : Nat) (z : XY) := (z.2-1).natAbs+n*(z.1-1).natAbs

theorem idx_bound {z : XY} (good : InBoard n z) : idx n z<n*n := by
  unfold InBoard at good
  have step := Nat.mul_le_mul_left n (show (z.1-1).natAbs+1≤n by omega)
  rw [Nat.mul_succ] at step
  unfold idx
  omega

theorem idx_inj {z w : XY} (a : InBoard n z) (b : InBoard n w)
    (same : idx n z=idx n w) : z=w := by
  unfold InBoard at a b
  have pos : 0<n := by omega
  unfold idx at same
  have r := congrArg (fun i : Nat => i/n) same
  dsimp only at r
  rw [Nat.add_mul_div_left _ _ pos,Nat.add_mul_div_left _ _ pos,
      Nat.div_eq_of_lt (show (z.2-1).natAbs<n by omega),
      Nat.div_eq_of_lt (show (w.2-1).natAbs<n by omega)] at r
  have e : (z.1-1).natAbs=(w.1-1).natAbs := by omega
  rw [e] at same
  exact Prod.ext (by omega) (by omega)



def Sorted (n : Nat) : List XY → Prop
  | [] => True
  | r::roots => InBoard n r ∧ (∀ s, s∈roots → idx n s<idx n r) ∧ Sorted n roots

def packed (n : Nat) : Nat → List XY → Nat
  | _,[] => 0
  | k,r::roots => ball (idx n r) k + packed n (k-1) roots

theorem packed_small {roots : List XY} (order : Sorted n roots)
    (size : roots.length≤k) (bound : ∀ r, r∈roots → idx n r<u) :
    packed n k roots < ball u k := by
  induction roots generalizing k u with
  | nil => rw [packed]; exact ball_pos _ _
  | cons r roots ih =>
    obtain ⟨_,less,tail⟩ := order
    cases k with
    | zero => simp at size
    | succ k =>
      have sub := ih tail (k:=k) (by simpa using size) less
      have mono := ball_mono (k+1)
        (show idx n r+1≤u from bound r (List.mem_cons_self _ _))
      rw [ball] at mono
      rw [packed,Nat.succ_sub_one]
      omega

theorem packed_bound {roots : List XY} (order : Sorted n roots)
    (size : roots.length≤k) : packed n k roots < ball (n*n) k := by
  apply packed_small order size
  intro r hr
  clear size
  induction roots with
  | nil => contradiction
  | cons s roots ih =>
    rcases List.mem_cons.mp hr with h|h
    · rw [h]
      exact idx_bound order.1
    exact ih order.2.2 h

theorem packed_inj {roots others : List XY} (ord : Sorted n roots) (ord' : Sorted n others)
    (sz : roots.length≤k) (sz' : others.length≤k)
    (same : packed n k roots=packed n k others) : roots=others := by
  induction roots generalizing k others with
  | nil =>
    cases others with
    | nil => rfl
    | cons r ss =>
      rw [packed,packed] at same
      have := ball_pos (idx n r) k
      omega
  | cons r rs ih =>
    cases others with
    | nil =>
      rw [packed,packed] at same
      have := ball_pos (idx n r) k
      omega
    | cons t ts =>
      have eq : idx n r=idx n t := by
        by_cases a : idx n r<idx n t
        · have h := packed_small ord sz (u:=idx n t) (by
            intro s hs
            rcases List.mem_cons.mp hs with h|h
            · exact h ▸ a
            exact Nat.lt_trans (ord.2.1 s h) a)
          rw [same,packed] at h
          omega
        by_cases b : idx n t<idx n r
        · have h := packed_small ord' sz' (u:=idx n r) (by
            intro s hs
            rcases List.mem_cons.mp hs with h|h
            · exact h ▸ b
            exact Nat.lt_trans (ord'.2.1 s h) b)
          rw [←same,packed] at h
          omega
        omega
      have e := idx_inj ord.1 ord'.1 eq
      subst t
      rw [packed,packed] at same
      rw [List.length_cons] at sz sz'
      exact congrArg (r::·) (ih ord.2.2 ord'.2.2 (k:=k-1) (by omega) (by omega) (by omega))

end Ink
end Geo.Basin
