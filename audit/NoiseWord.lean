-- SPDX-License-Identifier: MIT
-- 精确比较的反例。交替空一位把任意二进制输入埋在边长的低位，再由边长本身恢复输入。
set_option maxHeartbeats 1200000
namespace CubicNoise

abbrev Stream := Nat → Bool
abbrev Language := List Bool → Bool

def word : Nat → Stream → List Bool
  | 0,_ => []
  | m+1,x => x m::word m x

def input (x : Stream) (i : Nat) : Nat := if x i then 1 else 0

def payload : Nat → Stream → Nat
  | 0,_ => 0
  | m+1,x => payload m x + 4^m*input x m

def height (m : Nat) := 4*m+4
def N (m : Nat) := 2^height m
def midpoint (m : Nat) := 2^(2*height m-1)
def side (m : Nat) (x : Stream) := N m+payload m x
def budget (m : Nat) (x : Stream) := (N m)^3+midpoint m+3*(N m)^2*payload m x

def decode (n i : Nat) : Bool := decide ((n/4^i)%4=1)
def lengthOf (n : Nat) := (n.log2-4)/4

theorem bounded (m : Nat) (x : Stream) : payload m x<4^m := by
  induction m with
  | zero => exact Nat.zero_lt_succ _
  | succ m ih =>
    rw [payload,input,Nat.pow_succ]
    split <;>simp <;>omega

theorem twice (m : Nat) : 2^(2*m)=4^m := by
  rw [Nat.pow_mul]

theorem shape (m : Nat) : N m=4^m*(16*4^m) := by
  rw [N,height,show 4*m+4=2*m+(4+2*m) by omega,
    Nat.pow_add,Nat.pow_add,twice]

theorem mid (m : Nat) : 2*midpoint m=(N m)^2 := by
  rw [midpoint,N,Nat.mul_comm 2 (2^_),←Nat.pow_succ,
    show (2*height m-1).succ=height m*2 by unfold height;omega,Nat.pow_mul]

theorem large (m : Nat) : 16≤N m := by
  have a : 4≤height m := by unfold height;omega
  exact Nat.pow_le_pow_right (show 0<2 by decide) a

theorem below (m : Nat) (x : Stream) : payload m x<N m := by
  rw [shape]
  exact Nat.lt_of_lt_of_le (bounded m x)
    (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))))

theorem length_recover (m : Nat) (x : Stream) : lengthOf (side m x)=m := by
  have p := below m x
  have lo : 2^height m≤side m x := Nat.le_add_right _ _
  have hi : side m x<2^(height m+1) := by
    rw [side,Nat.pow_succ]
    unfold N at p ⊢;omega
  have nz : side m x≠0 := by have := Nat.pow_pos (show 0<2 by decide) (n:=height m);omega
  have e := Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.log2_lt nz).mpr hi)) ((Nat.le_log2 nz).mpr lo)
  rw [lengthOf,e,height]
  omega

theorem payload_read {m i : Nat} (x : Stream) (hi : i<m) (k : Nat) :
    decode (payload m x + 4^m*k) i=x i := by
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
    have e : payload (m+1) x+4^(m+1)*k =
        payload m x+4^m*(input x m+4*k) := by
      rw [payload,Nat.pow_succ,Nat.mul_assoc,Nat.mul_add,Nat.add_assoc]
    rw [e]
    by_cases top : i=m
    · subst i
      rw [decode,Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
        Nat.div_eq_of_lt (bounded m x),Nat.zero_add,Nat.add_mul_mod_self_left,input]
      cases x m <;>decide
    exact ih (by omega) _

theorem decode_word (m : Nat) (x : Stream) : word m (decode (side m x))=word m x := by
  have same (i : Nat) (h : i<m) : decode (side m x) i=x i := by
    rw [side,Nat.add_comm,shape]
    exact payload_read x h _
  have upto (t : Nat) (h : t≤m) : word t (decode (side m x))=word t x := by
    induction t with
    | zero => rfl
    | succ t ih => rw [word,word,same t h,ih (by omega)]
  exact upto _ (Nat.le_refl _)

end CubicNoise
#print axioms CubicNoise.length_recover
#print axioms CubicNoise.decode_word
