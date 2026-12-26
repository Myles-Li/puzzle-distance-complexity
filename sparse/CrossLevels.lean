-- 一组线路的逻辑长是 4k²(b−4)，隐藏在全盘面积内。窗口数量与二进制长度同阶。
import sparse.CrossGuard
import sparse.CrossStock
import sparse.ScaleTail
namespace Ticket.Fold.Unit.Big
open SlideCore SharedGrid Freight Rated
variable {n u x y z a c d w i j : Nat}

theorem clock_bound (e : Big n u) : height n+1≤stages u := by
  have p := e.large
  have z := Ticket.Scale.pow64 (show 16≤u by omega)
  have high : n<2^(2+u*20) := by
    rw [Nat.pow_add,Nat.pow_mul] -- 此处先把复合次数恢复成幂的幂
    have w := Nat.pow_le_pow_left (show u≤2^u by omega) 20
    have := e.upper
    have := unit 20 e.pos
    rw [show 2^2=4 by decide]
    omega
  have t := (Nat.log2_lt (show n≠0 by have := e.nbig;omega)).mpr high
  have k : u≤fail u := e.unit_le (by decide)
  have := e.fail_low
  unfold height stages;omega

theorem timeline (e : Big n u) : n*n≤2^(height n) := by
  have a : n≤2^(n.log2+1) := Nat.le_of_lt ((Nat.log2_lt
    (show n≠0 by have := e.nbig;omega)).mp (Nat.lt_succ_self _))
  rw [height,Nat.two_mul,Nat.pow_add]
  exact Nat.mul_le_mul a a

theorem h_le (e : Big n u) : high u≤n := by
  have p : 100000≤base u := by have := e.bbig;have := e.large;omega
  refine Nat.le_trans ?_ e.lo
  rw [high,Nat.mul_comm,←bin_base]
  exact Nat.mul_le_mul_left _ p

theorem thin (e : Big n u) : thinSize (bins u) (bulk n u)≤n*n := by
  have l : 4*bins u≤n := by
    have t := Nat.mul_le_mul_left (bins u) (show 4≤bulk n u by have := e.whole;omega)
    rw [Nat.mul_comm];exact Nat.le_trans t (Nat.le_of_lt e.fit)
  exact Nat.mul_le_mul l (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 4)) (Nat.le_of_lt e.fit))

theorem levels (e : Big n u) :
    RatedLine.Cross.Sizes (bins u) (thinSize (bins u) (bulk n u)) (bulk n u)
      (height n) (high u) (stages u) (minLoad u) := by
  have p := e.nbig
  have den : high u≤n*n := Nat.le_trans e.h_le (Nat.le_mul_of_pos_right _ (by omega))
  refine ⟨e.clock_bound,by unfold high;omega,Nat.le_trans den e.timeline,Nat.le_trans e.thin e.timeline,
    ?_,by have := e.whole;omega⟩
  have z := Nat.mul_le_mul_left (bins u)
    (show 12*res u≤100000*minLoad u by unfold minLoad;have := e.large;have := e.rbig;omega)
  rw [Nat.mul_left_comm _ 12,Nat.mul_left_comm _ 100000,←base_eq] at z
  rw [high,Nat.mul_assoc]
  have := e.bulk_hi;omega

#print axioms levels
end Ticket.Fold.Unit.Big

