-- SPDX-License-Identifier: MIT
-- 对总长度恰为 m 的查询，按尺寸模常数存阈值。解码器不接收真值表 D。
import SizeCodec
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
namespace SizeGate
open Mode Threshold
variable {a s t m n k w i r : Nat} {D : Nat → Nat}

def Lower (D : Nat → Nat) (a s : Nat) := ∀ n, 2≤n → n^a ≤ 2^s*D n
def Upper (D : Nat → Nat) (a t : Nat) := ∀ n, 2≤n → D n ≤ 2^t*n^a
def active (a s t m n k : Nat) :=
  2≤n ∧ n+width k+1=m ∧ n^a≤2^s*k ∧ k<2^t*n^a

theorem active.pos (h : active a s t m n k) : k≠0 := by
  obtain ⟨hn,_,e,_⟩ := h
  have pos : 0<n^a := Nat.pow_pos (by omega)
  intro z; rw [z,Nat.mul_zero] at e; omega

theorem active.gap {u v : Nat} (h : active a s t m n k)
    (g : active a s t m u v) (o : n≤u) : u≤n+s+t := by
  have w : n+k.log2=u+v.log2 := by
    have f := h.2.1; have l := g.2.1
    unfold width at f l; omega
  exact advice_window o w (Nat.log2_self_le h.pos) (in_width v) h.2.2.2 g.2.2.1

def cells (s t : Nat) := s+t+1
def fieldWidth (a t m : Nat) := t+a*width m+1
def adviceLen (a s t m : Nat) := cells s t * fieldWidth a t m

theorem gap_mod {n u c : Nat} (e : n%c=u%c) (l : n<u+c) (r : u<n+c) :
    n=u := by
  have en := Nat.mod_add_div n c
  have eu := Nat.mod_add_div u c
  cases Nat.lt_or_ge (n/c) (u/c) with
  | inl a =>
    have f := Nat.mul_le_mul_left c (show n/c+1≤u/c from a)
    rw [Nat.mul_succ] at f; omega
  | inr a =>
    by_cases eq : u/c=n/c
    · rw [eq] at eu; omega
    have f := Nat.mul_le_mul_left c (show u/c+1≤n/c by omega)
    rw [Nat.mul_succ] at f; omega

theorem active.unique {u v : Nat} (h : active a s t m n k)
    (g : active a s t m u v) (e : n%cells s t=u%cells s t) : n=u := by
  apply gap_mod e
  · unfold cells
    by_cases o : u≤n
    · have := g.gap h o; omega
    omega
  unfold cells
  by_cases o : n≤u
  · have := h.gap g o; omega
  omega

theorem threshold_fits (u : Upper D a t) (h : active a s t m n k) :
    D n < 2^fieldWidth a t m := by
  have en : n≤m := by have := h.2.1; omega
  have em : n≤2^width m := Nat.le_trans en (Nat.le_of_lt (in_width m))
  have z := Nat.mul_le_mul_left (2^t) (Nat.pow_le_pow_left em a)
  rw [← Nat.pow_mul,Nat.mul_comm (width m) a,← Nat.pow_add] at z
  exact Nat.lt_of_le_of_lt (Nat.le_trans (u n h.1) z) (Nat.pow_lt_pow_of_lt (by decide) (Nat.lt_succ_self _))


-- 按槽号升序拼接等长二进制字，读取时只用区间切片。
def pack (w : Nat) (F : Nat → Nat) : Nat → Bits
  | 0 => []
  | r+1 => pack w F r ++ put w (F r)
def fetch (w i : Nat) (v : Bits) := value ((v.drop (i*w)).take w)

theorem pack_len (w : Nat) (F : Nat → Nat) (r : Nat) : (pack w F r).length=r*w := by
  induction r with
  | zero => simp [pack]
  | succ r ih => simp [pack,ih,Nat.succ_mul]

theorem drop_eq (x y : Bits) : (x++y).drop x.length=y := by
  induction x with
  | nil => rfl
  | cons b x ih => simpa using ih
theorem take_eq (x y : Bits) : (x++y).take x.length=x := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [ih]
theorem pack_cut (w : Nat) (F : Nat → Nat) (hi : i<r) :
    ∃ tail : Bits, pack w F r = pack w F i ++ (put w (F i) ++ tail) := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases e : i=r
    · subst i; exact ⟨[],by simp [pack]⟩
    obtain ⟨t,h⟩ := ih (by omega)
    exact ⟨t++put w (F r),by rw [pack,h]; simp [List.append_assoc]⟩
theorem fetch_pack (F : Nat → Nat) (h : i<r) (f : F i<2^w) :
    fetch w i (pack w F r)=F i := by
  obtain ⟨tail,eq⟩ := pack_cut w F h
  have cut : (put w (F i)++tail).take w=put w (F i) := by
    simpa only [put_len] using take_eq (put w (F i)) tail
  rw [fetch,eq,← pack_len w F i,drop_eq,cut]
  exact put_ok _ _ f

-- 仅在建议的存在性中选择有活跃查询的代表尺寸。没有活跃查询的槽可任填。
theorem slots_exist (D : Nat → Nat) (a s t m : Nat) :
    ∃ F : Nat → Nat, ∀ n k, active a s t m n k → F (n%cells s t)=D n := by
  let Q (i n : Nat) := ∃ k, active a s t m n k ∧ n%cells s t=i
  have pick (i : Nat) : ∃ r, ∀ n, Q i n → D r=D n := by
    by_cases e : ∃ z, Q i z
    · obtain ⟨r,k,h,eq⟩ := e
      refine ⟨r,?_⟩
      rintro n ⟨v,g,en⟩
      exact congrArg D (h.unique g (eq.trans en.symm))
    exact ⟨0,fun n hn => False.elim (e ⟨n,hn⟩)⟩
  exact ⟨fun i => D (Classical.choose (pick i)),
         fun n k h => Classical.choose_spec (pick _) n ⟨k,h,rfl⟩⟩

def readAdvice (a s t : Nat) (v : Bits) (z : Tape) : Bool :=
  match parse unary z with
  | none => false
  | some (n,k) =>
    if 2^s*k < n^a then false else if 2^t*n^a ≤ k then true else
      decide (fetch (fieldWidth a t z.length) (n%cells s t) v ≤ k)


theorem answer (lo : Lower D a s) (hi : Upper D a t) (m : Nat) :
    ∃ v : Bits, v.length=adviceLen a s t m ∧
      ∀ z : Tape, z.length=m → (readAdvice a s t v z=true ↔ Gate (threshold D) unary z) := by
  obtain ⟨F,hF⟩ := slots_exist D a s t m
  let w := fieldWidth a t m
  refine ⟨pack w F (cells s t),pack_len _ _ _,?_⟩
  intro z hz
  unfold readAdvice Gate
  cases e : parse unary z with
  | none => simp
  | some p =>
    obtain ⟨n,k⟩ := p
    obtain ⟨hn,ez⟩ := (parse_iff _ _ _ _).mp e
    rw [ez,unary_len] at hz
    simp only [threshold,ez,unary_len,hz]
    by_cases l : 2^s*k<n^a
    · have bad : ¬D n≤k := by
        intro e
        have u := Nat.mul_le_mul_left (2^s) e
        have r := lo n hn
        omega
      simp [l,bad]
    by_cases h : 2^t*n^a ≤ k
    · simp [l,h,Nat.le_trans (hi n hn) h]
    have y : active a s t m n k := ⟨hn,hz,by omega,by omega⟩
    have fy := hF n k y
    have fit : F (n%cells s t)<2^w := by rw [fy]; exact threshold_fits hi y
    have got := fetch_pack F (Nat.mod_lt n (show 0<cells s t from Nat.succ_pos _)) fit
    change fetch (fieldWidth a t m) _ _=_ at got
    simp only [if_neg l,if_neg h,got,fy,decide_eq_true_eq]

theorem logarithmic (a s t m : Nat) :
    adviceLen a s t m ≤ (s+t+1)*(t+a+1)*width m := by
  have pos := width_pos m
  have ht := Nat.mul_le_mul_left (t+1) (show 1≤width m from pos)
  rw [Nat.mul_one,Nat.add_mul,Nat.one_mul] at ht
  unfold adviceLen cells fieldWidth
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]; omega

end SizeGate
#print axioms SizeGate.active.unique
#print axioms SizeGate.fetch_pack
#print axioms SizeGate.answer
#print axioms SizeGate.logarithmic
