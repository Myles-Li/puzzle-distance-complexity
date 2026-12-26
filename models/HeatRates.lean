-- SPDX-License-Identifier: MIT
-- 用纯自然数不等式统一两端温度，无须对实数取对数或对接受率作除法。
import HeatSize
import HeatAverage
namespace Geo.Basin.Heat
set_option maxHeartbeats 1000000
variable {n L r s A B t u v mass : Nat}

def ticks (r : Nat) := 2^(r/2)-1

theorem width (r : Nat) : ticks r+1=2^(r/2) :=
  Nat.sub_add_cancel (Nat.pow_pos (by decide))

-- 一次平均损失 t+1，另一次取所有首次命中时刻的并集也损失 t+1。
theorem twice (time : t+1≤2^(r/2)) : (t+1)*(t+1)≤2^r := by
  refine Nat.le_trans (Nat.mul_le_mul time time) ?_
  rw [←Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

-- 为便于零接受率的一致处理，只约消时间、L 或总掷币数 B 的幂。
theorem hot_scale (pos : 0<L) (enough : 2^28*n≤s*L)
    (temp : B*B*L≤A*A*(2^26*n)) : 4*(B*B)≤s*(A*A) := by
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    L*(4*(B*B))=4*(B*B*L) := by ac_rfl
    _ ≤ 4*(A*A*(2^26*n)) := Nat.mul_le_mul_left _ temp
    _ = A*A*(2^28*n) := by rw [show 2^28=4*2^26 by decide]; ac_rfl
    _ ≤ A*A*(s*L) := Nat.mul_le_mul_left _ enough
    _ = L*(s*(A*A)) := by ac_rfl

theorem hot_count (den : 0<B) (time : t+1≤2^(r/2))
    (scale : 4*(B*B)≤s*(A*A))
    (row : s^r*v≤(t+1)*u)
    (all : u*A^(2*r)≤(t+1)*mass*B^(2*r)) : v*2^r≤mass := by
  apply Nat.le_of_mul_le_mul_left _
    (Nat.mul_pos (show 0<2^r from Nat.pow_pos (by decide))
      (show 0<B^(2*r) from Nat.pow_pos den))
  calc
    2^r*B^(2*r)*(v*2^r)=(4*(B*B))^r*v := by
      rw [Nat.pow_mul B, Nat.pow_two, Nat.mul_pow 4, show 4=2*2 by decide, Nat.mul_pow 2 2]
      ac_rfl
    _ ≤ (s*(A*A))^r*v := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left scale r)
    _ = A^(2*r)*(s^r*v) := by rw [Nat.mul_pow, Nat.pow_mul A, Nat.pow_two]; ac_rfl
    _ ≤ A^(2*r)*((t+1)*u) := Nat.mul_le_mul_left _ row
    _ = (t+1)*(u*A^(2*r)) := by ac_rfl
    _ ≤ (t+1)*((t+1)*mass*B^(2*r)) := Nat.mul_le_mul_left _ all
    _ = (t+1)*(t+1)*B^(2*r)*mass := by ac_rfl
    _ ≤ 2^r*B^(2*r)*mass := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (twice time))

theorem hot {α : Type} {l : List α} (den : 0<B) (pos : 0<L)
    (size : l.length=s^r) (enough : 2^28*n≤s*L)
    (time : t+1≤2^(r/2)) (temp : B*B*L≤A*A*(2^26*n))
    (row : l.length*v≤(t+1)*u)
    (all : u*A^(2*r)≤(t+1)*mass*B^(2*r)) : v*2^r≤mass := by
  rw [size] at row
  exact hot_count den time (hot_scale pos enough temp) row all

theorem cold (high : r*2^34≤n*L) (time : t+1≤2^(r/2))
    (barrier : v*2^(n*L/16)≤(t+1)*mass) : v*2^r≤mass := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos t)
  calc
    (t+1)*(v*2^r) ≤ 2^(r/2)*(v*2^r) := Nat.mul_le_mul_right _ time
    _ = v*2^(r/2+r) := by rw [Nat.pow_add]; ac_rfl
    _ ≤ v*2^(n*L/16) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ (t+1)*mass := barrier

#print axioms average
#print axioms hot
#print axioms cold
end Geo.Basin.Heat
