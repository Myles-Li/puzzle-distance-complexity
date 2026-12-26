/-
SPDX-License-Identifier: MIT
从三行带供给到共同初盘的几何见证。层数 r 仍可变。
路径总损失至多 4+r(16n+12)。到中点已走的真实长度至少 r³。
-/
import LoomStack
open Belt Belt.Reversed ClearRows Parking OptimalSearch OptimalSearch.Sliding.Hard
namespace Loom.Route
set_option maxHeartbeats 1300000
variable {n r w : Nat}

def factor : Nat := 16384*16384*16384
def discount : Nat := (1+1)*factor
def count (r : Nat) := (r^r)^r

theorem count_formula (r : Nat) : count r = r^(r*r) := (Nat.pow_mul r r r).symm
theorem count_pos (r : Nat) : 0<count r := Nat.pow_pos (base_pos r)

theorem cube (close : n≤16384*r) : n*n*n ≤ factor*depth r r := by
  have c := Nat.mul_le_mul (Nat.mul_le_mul close close) close
  rw [Nat.mul_mul_mul_comm 16384 r 16384 r,
    Nat.mul_mul_mul_comm (16384*16384) (r*r) 16384 r,Nat.mul_assoc r r r] at c
  exact c

theorem total_fee (h : Size n r) (positive : 0<r) :
    4 + r*(16*n+12) ≤ n*n := by
  have big := h.large
  have cap := Nat.mul_le_mul_right n h.bands
  rw [Nat.mul_assoc 4096] at cap
  have small := Nat.le_mul_of_pos_right r (show 0<n by omega)
  rw [Nat.mul_add,Nat.mul_left_comm r 16]
  rw [Nat.mul_comm r 12]
  omega

theorem fee_limit (h : Size n r) (positive : 0<r) :
    4+fee (tileset n r) r+fee (tileset n r) r ≤ n*n := by
  have bill : 4 + r*(8*n+6) + r*(8*n+6) = 4 + r*(16*n+12) := by
    rw [Nat.add_assoc,←Nat.mul_add]
    have eq : 8*n+6+(8*n+6)=16*n+12 := by omega
    rw [eq]
  exact Nat.le_trans (Nat.le_of_eq bill) (total_fee h positive)

def finalBoard (n : Nat) (F : XY → XY) : Puzzle n :=
  (fun i => F ((seed n).1 i),(seed n).2)

-- S 的空格固定在 (3,1)，且共同初盘的标签变换不依赖编码。
theorem supplied (h : Size n r) (positive : 0<r) (close : n≤16384*r)
    (s : Supply (tileset n r) r) :
    ∃ S : Puzzle n, S.2=(3,1) ∧ ∃ out : Fin (count r) → Puzzle n,
      (∀ i j, out i=out j → i=j) ∧ Witness n r 1 factor S out := by
  have lanes : Lanes (tileset n r) 3 r := fun t ht => ((prepare h) t ht).1
  obtain ⟨F,_,run⟩ := stack_path s lanes
  let S := finalBoard n F
  have bill := fee_limit h positive
  have init : PathCost (tileset n r) (start n) (seed n) 0 4 := by
    have u := to_seed h
    obtain ⟨k,_,path,cost⟩ := u.path
    exact ⟨k,Nat.zero_le _,path,cost,u.solid⟩
  have one (j : Fin (count r)) :
      ∃ u, Archive s 3 r (stack r r j) (seed n) u ∧
        ∃ g h, Walk (RealEdge n) (start n) h u ∧ Walk (RealEdge n) u g S ∧
          g+h + pot (tileset n r) S ≤ pot (tileset n r) (start n) + 1*(n*n) ∧
          n*n*n ≤ factor*h := by
    obtain ⟨u,v,first,last,map,_,read⟩ :=
      run (seed n) (to_seed h).solid (seed_blank n) (prepare h) (stack r r j)
    have eq : v=S := Prod.ext (funext map.2) map.1
    rw [eq] at last
    have front := chain init first (L:=depth r r) (H:=4+fee (tileset n r) r)
      (by omega) (Nat.le_refl _)
    obtain ⟨t,lower,a,ca,_⟩ := front
    obtain ⟨z,_,b,cb,_⟩ := last
    exact ⟨u,read,z,t,a,b,by omega,Nat.le_trans (cube close) (Nat.mul_le_mul_left _ lower)⟩
  obtain ⟨out,path⟩ := Classical.axiomOfChoice one
  refine ⟨S,seed_blank n,out,?_,fun i => (path i).2⟩
  intro i j eq
  have read := (path i).1
  rw [eq] at read
  exact stack_inj i j (archive_inj (d:=tileset n r) (to_seed h).solid (seed_blank n)
    read (path j).1)

theorem family (big : 65536≤n) (mult : 8 ∣ n)
    (s : Supply (tileset n (n/8192)) (n/8192)) :
    ∃ S : Puzzle n, S.2=(3,1) ∧ ∃ out : Fin (count (n/8192)) → Puzzle n,
      (∀ i j, out i=out j → i=j) ∧ Witness n (n/8192) 1 factor S out :=
  supplied ⟨big,mult,by omega⟩ (by omega) (by omega) s

theorem bit_count (big : 65536≤n) (wide : 2^w≤2*(n*n)) :
    2^(w*(n*n))≤(count (n/8192))^(2^34) := exponential big wide

#print axioms total_fee
#print axioms supplied
#print axioms family
#print axioms bit_count
end Loom.Route
