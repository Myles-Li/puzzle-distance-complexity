-- 以二进制块覆盖任意前缀。从 1 出发的链在倍增时只新添首尾各一段。
import Init
namespace BinaryPrefix
variable {h i j x y z a b t u v m k : Nat}

def Block (h x y : Nat) := ∃ v≤h, ∃ m, 0<m ∧ x=m*2^v ∧ y=(m+1)*2^v

theorem gap (e : Block h x y) : 0<x ∧ x<y ∧ y≤2*x := by
  obtain ⟨v,_,m,mp,rfl,rfl⟩ := e
  have p : 0<2^v := Nat.pow_pos (by omega)
  have q := Nat.mul_le_mul_right (2^v) (show 1≤m from mp)
  rw [Nat.one_mul] at q
  rw [Nat.succ_mul]
  omega

theorem twice (e : Block h x y) : Block (h+1) (2*x) (2*y) := by
  obtain ⟨v,vh,m,mp,rfl,rfl⟩ := e
  exact ⟨v+1,by omega,m,mp,by rw [Nat.pow_succ,Nat.mul_comm 2 (_*_ ),Nat.mul_assoc],
    by rw [Nat.pow_succ,Nat.mul_comm 2 (_*_ ),Nat.mul_assoc]⟩

theorem point (h x : Nat) (p : 0<x) : Block h x (x+1) :=
  ⟨0,Nat.zero_le _,x,p,by simp,by simp⟩

inductive Chain (h : Nat) : Nat → Nat → Prop where
  | start : Chain h 1 0
  | next {x y t : Nat} (prev : Chain h x t) (block : Block h x y) : Chain h y (t+1)

theorem stretch (r : Chain h i t) : Chain (h+1) (2*i) (t+1) := by
  induction r with
  | start => exact .next .start (point _ _ (by omega))
  | next _ b ih => exact .next ih (twice b)

theorem binary (h i : Nat) (ip : 1≤i) (bound : i≤2^h) :
    ∃ t≤2*h, Chain h i t := by
  induction h generalizing i with
  | zero =>
    have e : i=1 := by simp only [Nat.pow_zero] at bound;omega
    exact ⟨0,Nat.zero_le _,e.symm ▸ Chain.start⟩
  | succ h ih =>
    by_cases e : i=1
    · subst i;exact ⟨0,Nat.zero_le _,.start⟩
    rw [Nat.pow_succ] at bound
    obtain ⟨t,th,r⟩ := ih (i/2) (by omega) (by omega)
    have g := stretch r
    by_cases even : 2*(i/2)=i
    · rw [even] at g
      exact ⟨_,by omega,g⟩
    have w := Chain.next g (point _ _ (by omega))
    rw [show 2*(i/2)+1=i by omega] at w
    exact ⟨_,by omega,w⟩

-- 每个位置、每个层号只需存放一个右端点。
theorem unique (low : u*2^v≤i) (high : i<(u+1)*2^v)
    (low' : m*2^v≤i) (high' : i<(m+1)*2^v) : u=m := by
  by_cases a : u<m
  · have e := Nat.mul_le_mul_right (2^v) (show u+1≤m from a);omega
  by_cases b : m<u
  · have e := Nat.mul_le_mul_right (2^v) (show m+1≤u from b);omega
  omega

def table (f : Nat → Nat) : Nat → List Nat
  | 0 => [f 0]
  | h+1 => f (h+1) :: table f h

theorem size (h : Nat) (f : Nat → Nat) : (table f h).length=h+1 := by
  induction h with
  | zero => rfl
  | succ h ih => simp [table,ih]
theorem contains (h : Nat) (f : Nat → Nat) (i : Nat) (hi : i≤h) : f i∈table f h := by
  induction h with
  | zero => subst_vars;simp [table,show i=0 by omega]
  | succ h ih =>
    by_cases e : i=h+1
    · rw [table,e];exact List.mem_cons.mpr (Or.inl rfl)
    rw [table];exact List.mem_cons.mpr (Or.inr (ih (by omega)))

#print axioms binary
end BinaryPrefix
