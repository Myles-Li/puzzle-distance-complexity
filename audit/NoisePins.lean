-- SPDX-License-Identifier: MIT
-- 二进制字段按最高位在前排列。字面量只有常量和正向复制。
import NoiseTable
set_option maxHeartbeats 1200000
namespace CubicNoise

inductive Pin where
  | lo
  | hi
  | copy (i : Nat)

def bit (x : Stream) : Pin → Nat
  | .lo => 0
  | .hi => 1
  | .copy i => input x i

def value (x : Stream) : List Pin → Nat
  | [] => 0
  | p::l => bit x p * 2^l.length + value x l

def fit (m : Nat) (l : List Pin) := ∀ i, Pin.copy i∈l → i<m

def zero : Nat → List Pin
  | 0 => []
  | n+1 => .lo::zero n

def stripe (both : Bool) : Nat → List Pin
  | 0 => []
  | m+1 => (if both then .copy m else .lo)::(.copy m)::stripe both m

def body (both : Bool) (m : Nat) : List Pin := .hi::(zero (2*m+4)++stripe both m)

def sidePins (m : Nat) := body false m
def budgetPins (m : Nat) := body true m++(.hi::zero (2*height m-1))

theorem append (x : Stream) (u v : List Pin) :
    value x (u++v)=value x u*2^v.length+value x v := by
  induction u with
  | nil => simp [value]
  | cons p u ih =>
    rw [List.cons_append,value,ih,List.length_append,Nat.pow_add,value,Nat.add_mul,
      Nat.mul_assoc,Nat.add_assoc]

theorem zeros (n : Nat) (x : Stream) :
    (zero n).length=n ∧ value x (zero n)=0 ∧ ∀ m, fit m (zero n) := by
  induction n with
  | zero => simp [zero,value,fit]
  | succ n ih =>
    rw [zero,List.length_cons,value,bit,Nat.zero_mul,Nat.zero_add,ih.1,ih.2.1]
    refine ⟨rfl,rfl,?_⟩
    intro m i h
    exact ih.2.2 m i ((List.mem_cons.mp h).resolve_left (by intro h;contradiction))

theorem stripes (b : Bool) (m : Nat) (x : Stream) :
    (stripe b m).length=2*m ∧ value x (stripe b m)=(if b then 3 else 1)*payload m x ∧
    fit m (stripe b m) := by
  induction m with
  | zero => simp [stripe,value,payload,fit]
  | succ m ih =>
    rw [stripe,List.length_cons,List.length_cons,value,value,List.length_cons,ih.1,ih.2.1,
      Nat.pow_succ,twice,payload,bit]
    refine ⟨by omega,?_,?_⟩
    · cases b <;>simp [bit,Nat.mul_add,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
      · omega
      rw [Nat.mul_left_comm (input x m) 2,Nat.mul_left_comm (input x m) 3]
      omega
    intro i h
    cases b <;> simp at h <;> have := ih.2.2 i <;>
      first | omega | (by_cases e : i=m;omega;exact Nat.lt_succ_of_lt (this (h.resolve_left e)))

end CubicNoise
#print axioms CubicNoise.stripes
namespace CubicNoise

theorem member {x : Pin} {l r : List Pin} (h : x∈l++r) : x∈l ∨ x∈r := by
  induction l with
  | nil => exact .inr h
  | cons i l ih =>
    rcases List.mem_cons.mp h with e|q
    · exact .inl (List.mem_cons.mpr (.inl e))
    rcases ih q with a|a
    · exact .inl (List.mem_cons_of_mem _ a)
    exact .inr a

theorem headed (b : Bool) (m : Nat) (x : Stream) :
    (body b m).length=height m+1 ∧ value x (body b m)=
      N m+(if b then 3 else 1)*payload m x ∧ fit m (body b m) := by
  obtain ⟨a,c,d⟩ := stripes b m x
  obtain ⟨g,h,t⟩ := zeros (2*m+4) x
  unfold body
  rw [List.length_cons,value,List.length_append,g,a,
    show 2*m+4+2*m=height m by unfold height;omega,append,h,c,bit,Nat.one_mul,Nat.zero_mul,Nat.zero_add]
  refine ⟨rfl,rfl,?_⟩
  intro i p
  rcases member ((List.mem_cons.mp p).resolve_left (by intro e;contradiction)) with q|q
  · exact t m i q
  exact d i q

def Proper (m : Nat) (l : List Pin) := fit m l ∧ ∃ u, l=Pin.hi::u

theorem first (m : Nat) (x : Stream) :
    (sidePins m).length=4*m+5 ∧ value x (sidePins m)=side m x ∧ Proper m (sidePins m) := by
  obtain ⟨a,b,c⟩ := headed false m x
  refine ⟨?_,?_,c,_,rfl⟩
  · rw [sidePins,a,height]
  simpa [sidePins,side] using b

theorem second (m : Nat) (x : Stream) :
    (budgetPins m).length=12*m+13 ∧ value x (budgetPins m)=budget m x ∧
    Proper m (budgetPins m) := by
  obtain ⟨a,b,c⟩ := headed true m x
  obtain ⟨g,h,t⟩ := zeros (2*height m-1) x
  unfold budgetPins
  have l : (2*height m-1).succ=height m*2 := by unfold height;omega
  refine ⟨?_,?_,?_,_,rfl⟩
  · rw [List.length_append,a,List.length_cons,g,l,height];omega
  · rw [append,b,List.length_cons,g,l,Nat.pow_mul,value,bit] 
    rw [g,h,Nat.one_mul,Nat.add_zero,if_pos rfl]
    rw [budget,midpoint,N,Nat.add_mul,Nat.mul_comm _ ((2^height m)^2),
      ←Nat.pow_succ,Nat.mul_comm (3*payload m x),Nat.mul_left_comm _ 3,Nat.mul_assoc 3,
      show ((2^height m:Nat)^Nat.succ 2)=(2^height m)^3 by rfl]
    omega
  intro i hi
  rcases member hi with p|p
  · exact c i p
  exact t m i ((List.mem_cons.mp p).resolve_left (by intro e;contradiction))

end CubicNoise
#print axioms CubicNoise.first
#print axioms CubicNoise.second
