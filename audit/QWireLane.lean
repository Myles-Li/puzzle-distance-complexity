-- SPDX-License-Identifier: MIT
-- 由块级读数可逐位生成规范二进制输出。每一输出位选择常量或一个输入位，
-- 该选择只能依赖参数和位号，不能依赖具体输入。
import QWireBits
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
namespace WeightProjection
variable {m r j i B : Nat} {p : Pin} {ps : List Pin} {x : Bits}

def bit (v i : Nat) := v/2^i%2

def Wired (m : Nat) (f : Bits → Nat) :=
  ∀ j, (∃ c, c<2 ∧ ∀ x, Binary m x → bit (f x) j=c) ∨
    ∃ i, i<m ∧ ∀ x, Binary m x → bit (f x) j=x i

theorem bit_low (v i : Nat) : bit v i<2 := Nat.mod_lt _ (by decide)

theorem bit_divisor (n k d : Nat) (hd : d<k) :
    bit n d=bit (n%2^k) d := by
  have eq : 2^k=2^d*(2*2^(k-(d+1))) := by
    conv => lhs; rw [show k=d+(1+(k-(d+1))) by omega]
    rw [Nat.pow_add,Nat.pow_add 2 1,Nat.pow_one]
  have nEq : n=n%2^k + 2^d*(2*(2^(k-(d+1))*(n/2^k))) := by
    have expr := Nat.mod_add_div n (2^k)
    conv at expr => lhs; rhs; lhs; rw [eq]
    simp only [Nat.mul_assoc] at expr
    exact expr.symm
  unfold bit
  conv => lhs; lhs; lhs; rw [nEq]
  rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),Nat.add_mul_mod_self_left]

theorem block_bit (n i k : Nat) (pos : 0<k) :
    bit n i=bit (blockAt (2^k) (i/k) n) (i%k) := by
  have eq : 2^i=(2^k)^(i/k)*2^(i%k) := by
    rw [←Nat.pow_mul,←Nat.pow_add,Nat.div_add_mod]
  rw [blockAt,←bit_divisor _ _ _ (Nat.mod_lt i pos)]
  unfold bit
  rw [eq,Nat.div_div_eq_div_mul]

theorem slot_scaled {scale : Nat} (h : ∀ p, p∈ps → p.place=j → Pin.val x p=p.scale*scale) :
    atSlot j x ps=scan (fun p => if p.place=j then p.scale else 0) ps*scale := by
  induction ps with
  | nil => simp [atSlot,scan]
  | cons p ps ih =>
    have tail := ih (fun t a => h t (List.mem_cons_of_mem _ a))
    simp only [atSlot,scan,Nat.add_mul] at tail ⊢
    rw [tail]
    split
    · rename_i eq
      rw [h _ (List.mem_cons_self _ _) eq]
    simp

theorem slot_signal (ok : fit m ps) (unique : privatePins ps) (j : Nat) :
    let D := scan (fun p => if p.place=j then p.scale else 0) ps
    (∀ x, Binary m x → atSlot j x ps=D) ∨
    ∃ i, i<m ∧ ∀ x, Binary m x → atSlot j x ps=D*x i := by
  dsimp only
  by_cases existsVar : ∃ p, p∈ps ∧ p.place=j ∧ ∃ i, p.src=some i
  · obtain ⟨p,hit,place,i,src⟩ := existsVar
    refine .inr ⟨i,ok p hit i src,?_⟩
    intro x _
    apply slot_scaled
    intro q mem same
    simp [Pin.val,unique p hit i src q mem (same.trans place.symm)]
  left
  intro x _
  have eq : ∀ p, p∈ps → p.place=j → Pin.val x p=p.scale*1 := by
    intro p mem same
    cases e : p.src with
    | none => simp [Pin.val,e]
    | some i => exact False.elim (existsVar ⟨p,mem,same,i,e⟩)
  simpa only [Nat.mul_one] using slot_scaled eq

theorem wire_bits (ok : fit m ps) (unique : privatePins ps) (k : Nat) (pos : 0<k)
    (room : mass ps<2^k) : Wired m (fun x => packVal (2^k) x ps) := by
  intro j
  let D := scan (fun p => if p.place=j/k then p.scale else 0) ps
  rcases slot_signal ok unique (j/k) with constant|⟨i,hi,sig⟩
  · refine .inl ⟨bit D (j%k),bit_low _ _,?_⟩
    intro x hx
    rw [block_bit _ _ k pos,read_slot hx ok room,constant x hx]
  by_cases off : bit D (j%k)=0
  · refine .inl ⟨0,by decide,?_⟩
    intro x hx
    rw [block_bit _ _ k pos,read_slot hx ok room,sig x hx]
    change bit (D*x i) (j%k)=0
    have v := hx i hi
    rcases (show x i=0 ∨ x i=1 by omega) with h|h
    · simp [h,bit]
    simpa [h] using off
  refine .inr ⟨i,hi,?_⟩
  intro x hx
  rw [block_bit _ _ k pos,read_slot hx ok room,sig x hx]
  change bit (D*x i) (j%k)=x i
  have v := hx i hi
  rcases (show x i=0 ∨ x i=1 by omega) with h|h
  · simp [h,bit]
  rw [h,Nat.mul_one]
  have := bit_low D (j%k); omega

end WeightProjection
#print axioms WeightProjection.wire_bits
