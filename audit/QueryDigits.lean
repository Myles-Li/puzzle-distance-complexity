-- SPDX-License-Identifier: MIT
-- 不用实数对数或均值不等式，按每个切点所需的整位数求和。
-- Forced 保留压缩轨迹、输出和像外性假设，不把渐近尾界作为输入。
import QueryPacking
import SizeCodec
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace QueryPacking
open SizeGate
variable {m b u z B Q C V h P L : Nat}

inductive Forced (V C h P : Nat) : Prop
  | short (small : V≤h) : Forced V C h P
  | trace {σ α : Type} {arity : σ → Nat} {step : σ → Nat → σ}
      {s t : σ} {ds : List Digit} {w : Nat} (path : Trace arity step s ds t)
      (out : σ → α) (room : V=w+h+1) (cost : choices ds=2^(V-C)*P)
      (outside : ∀ z, z<2^w → out (run arity step ds.length s z)≠out t) :
      Forced V C h P

theorem Forced.limit (f : Forced V C h P) (le : C≤V) (price : P≤2^L) : C≤h+L := by
  cases f with
  | short small => omega
  | trace path out room cost outside =>
    have cap := active_capacity path out _ _ _ _ _ room cost outside
    have upper := Nat.mul_le_mul_left (2^(h+1)) (Nat.mul_le_mul_left (2^(V-C)) price)
    rw [← Nat.pow_add,← Nat.pow_add] at upper
    have strict := Nat.lt_of_lt_of_le cap upper
    by_cases claim : C≤h+L
    · exact claim
    have rev := Nat.pow_le_pow_right (by decide : 0<2)
      (show h+1+(V-C+L)≤V by omega)
    exact False.elim (Nat.not_le_of_lt strict rev)

theorem nat_gap (x : Nat) : x<2^x := by
  induction x with
  | zero => decide
  | succ x ih => rw [Nat.pow_succ]; omega

theorem cost_one (r B : Nat) : r+1≤2^(B+r/2^B) := by
  have pos : 0<2^B := Nat.pow_pos (by decide)
  have next := Nat.mod_lt r pos
  have div := Nat.mod_add_div r (2^B)
  have e := Nat.mul_le_mul_left (2^B) (show r/2^B+1≤2^(r/2^B) from nat_gap _)
  rw [Nat.mul_succ,← Nat.pow_add] at e
  omega

theorem div_merge (a b u : Nat) (pos : 0<u) : a/u+b/u ≤ (a+b)/u := by
  apply (Nat.le_div_iff_mul_le pos).mpr
  rw [Nat.add_mul,Nat.mul_comm (a/u),Nat.mul_comm (b/u)]
  exact Nat.add_le_add (Nat.mul_div_le _ _) (Nat.mul_div_le _ _)

theorem cut_cost (rows : List Row) (B : Nat) :
    choices (rows.map Row.digit) ≤ 2^(rows.length*B+queryCount rows/2^B) := by
  induction rows with
  | nil => simp [choices,queryCount]
  | cons r rs ih =>
    rw [List.map_cons,choices,List.length_cons,queryCount,Nat.succ_mul]
    have merged := div_merge r.queries.length (queryCount rs) (2^B) (Nat.pow_pos (by decide))
    have cost := Nat.mul_le_mul (cost_one r.queries.length B) ih
    rw [← Nat.pow_add] at cost
    exact Nat.le_trans cost (Nat.pow_le_pow_right (by decide) (by omega))

theorem packed (rows : List Row) (many : rows.length≤z)
    (calls : queryCount rows≤2^m*2^b) (u : Nat) (early : u≤m) :
    choices (rows.map Row.digit)≤2^(z*(b+u)+2^(m-u)) := by
  apply Nat.le_trans (cut_cost rows (b+u))
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.add_le_add (Nat.mul_le_mul_right _ many)
  have eq : 2^m*2^b=2^(b+u)*2^(m-u) := by
    rw [← Nat.pow_add,← Nat.pow_add,show m+b=b+u+(m-u) by omega]
  exact Nat.le_of_mul_le_mul_left
    (Nat.le_trans (Nat.mul_div_le _ _) (Nat.le_trans calls (Nat.le_of_eq eq)))
    (Nat.pow_pos (by decide))

end QueryPacking
#print axioms QueryPacking.Forced.limit
#print axioms QueryPacking.cut_cost
#print axioms QueryPacking.packed

namespace QueryPacking
variable {m b z H A C P : Nat}

-- 三种记账。没有有效尺寸时可逐个抄答案。其余两种分别记录所有截点，
-- 或记录每个尺寸在比较清单上的切点。参数 H 和 A 对所有长度固定。
inductive Bill (m b z H A C : Nat) : Prop
  | empty (zero : z=0) (proof : Forced (2^m) C H 1) : Bill m b z H A C
  | table (pos : 0<z) {h} (head : h≤H*(1+z+b)) (ds : List Digit)
      (many : ds.length≤z) (cheap : ∀ d, d∈ds → d.radix≤2^(A*b))
      (proof : Forced (2^m) C h (choices ds)) : Bill m b z H A C
  | cuts (pos : 0<z) {h} (head : h≤H*(1+z+b)) (rs : List Row)
      (many : rs.length≤z) (size : queryCount rs≤2^m*2^b)
      (proof : Forced (2^m) C h (choices (rs.map Row.digit))) : Bill m b z H A C

theorem list_bound (ds : List Digit) (K : Nat)
    (cheap : ∀ d, d∈ds → d.radix≤2^K) : choices ds≤2^(K*ds.length) := by
  induction ds with
  | nil => simp [choices]
  | cons d ds ih =>
    rw [choices,List.length_cons,Nat.mul_succ,Nat.add_comm (K*ds.length),Nat.pow_add]
    exact Nat.mul_le_mul (cheap d (List.mem_cons_self _ _))
      (ih (fun d h => cheap d (List.mem_cons_of_mem _ h)))

theorem head_limit {h S : Nat} (head : h≤H*(1+z+b)) (positive : 0<z)
    (units : 0<b) (cap : z*b≤S) : h≤3*H*S := by
  have l : z≤z*b := Nat.le_mul_of_pos_right _ units
  have r : b≤z*b := Nat.le_mul_of_pos_left _ positive
  have hi := Nat.mul_le_mul_left H (show 1+z+b≤3*S by omega)
  rw [Nat.mul_left_comm H 3,← Nat.mul_assoc] at hi
  exact Nat.le_trans head hi

theorem Bill.tail (bpos : 0<b) (le : C≤2^m) (u : Nat) (early : u≤m)
    (cap : z*b≤2^(m-u)) (bill : Bill m b z H A C) :
    C≤(3*H+A+2+u)*2^(m-u) := by
  have basic : 0<2^(m-u) := Nat.pow_pos (by decide)
  cases bill with
  | empty _ proof =>
    have h := proof.limit le (L:=0) (Nat.le_refl 1)
    exact Nat.le_trans (by omega : C≤3*H+A+2+u) (Nat.le_mul_of_pos_right _ basic)
  | table pos head ds many cheap proof =>
    have h := proof.limit le (list_bound ds _ cheap)
    have header := head_limit head pos bpos cap
    have cost := Nat.mul_le_mul_left A
      (Nat.le_trans (Nat.mul_le_mul_right _ many) cap)
    rw [Nat.mul_comm ds.length b,← Nat.mul_assoc A b] at cost
    apply Nat.le_trans h
    apply Nat.le_trans (Nat.add_le_add header cost)
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  | cuts pos head rs many size proof =>
    have h := proof.limit le (packed rs many size u early)
    have header := head_limit head pos bpos cap
    have zd := Nat.le_trans (Nat.le_mul_of_pos_right _ bpos) cap
    have cost := Nat.mul_le_mul_right u zd
    rw [Nat.mul_comm (2^(m-u)) u] at cost
    have nz := Nat.zero_le (A*2^(m-u))
    rw [Nat.mul_add] at h
    rw [Nat.add_mul,Nat.add_mul,Nat.add_mul]
    omega

end QueryPacking
#print axioms QueryPacking.Bill.tail
