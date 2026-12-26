-- SPDX-License-Identifier: MIT
-- 归约只输出真实字符串与极性。联合键、分数、常量及非法串全部在此编译。
import SatCircuit
import SizeAdvice
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
namespace SizeGate
open Threshold Mode
variable {P : Pred} {u : Mode} {L a s n k d : Nat}

structure Lit where
  pos : Bool
  word : Tape
abbrev Ask := Circuit → List Lit
def TrueLit (P : Pred) (u : Mode) (q : Lit) :=
  if q.pos then Gate P u q.word else ¬ Gate P u q.word
def Reduces (P : Pred) (u : Mode) (F : Ask) :=
  ∀ C : Circuit, SAT C ↔ SomeP (TrueLit P u) (F C)
def Karp (P : Pred) (u : Mode) (F : Circuit → Tape) :=
  ∀ C : Circuit, SAT C ↔ Gate P u (F C)
def direct (F : Circuit → Tape) : Ask := fun C => [⟨true,F C⟩]
theorem direct_ok {F : Circuit → Tape} (h : Karp P u F) : Reduces P u (direct F) := by
  intro C; simp [direct,TrueLit,h C]

-- 一元尺寸不依赖任何增长阶，也无需有效计算 P。双二进制才启用下界预处理。
def Low (P : Pred) (u : Mode) (a s : Nat) :=
  u=binary → ∀ n k, 2≤n → P n k → n^a≤2^s*k
theorem lower_low {D : Nat → Nat} (h : Lower D a s) : Low (threshold D) binary a s :=
  fun _ n _ hn hk => Nat.le_trans (h n hn) (Nat.mul_le_mul_left _ hk)
theorem free_low (P : Pred) (a s : Nat) : Low P unary a s := by intro h; contradiction

-- 第零键是真常量，第一键是假常量。其余用 2n 和 2n+1。
def meaning (P : Pred) (L : Nat) : Accept := fun name score =>
  if name=0 then True else if name=1 then False else
  if name%2=0 then P (name/2) score else ¬ P (name/2) (2^L-score)
theorem meaning_mono (h : Up P) (L : Nat) : Mono (meaning P L) := by
  intro i j k le
  unfold meaning
  split
  · exact id
  split
  · exact id
  split
  · exact h _ _ _ le
  exact fun e f => e (h _ _ _ (by omega) f)

def refused (pos : Bool) : Nat × Nat := (if pos then 1 else 0,0)
def compile (u : Mode) (L a s : Nat) (z : Lit) : Nat × Nat :=
  match parse u z.word with
  | none => refused z.pos
  | some (n,k) =>
    if u=binary ∧ 2^s*k<n^a then refused z.pos
    else if z.pos then (2*n,k) else (2*n+1,2^L-k)

theorem compiled_ok (h : Low P u a s) (z : Lit) (hw : z.word.length≤L) :
    TrueLit P u z ↔ meaning P L (compile u L a s z).1 (compile u L a s z).2 := by
  unfold TrueLit Gate compile
  cases e : parse u z.word with
  | none => cases z.pos <;> simp [refused,meaning]
  | some p =>
    obtain ⟨n,k⟩ := p
    have info := parsed_size e
    have hn := info.1
    have le : k≤2^L := Nat.le_trans (Nat.le_of_lt (in_width k))
      (Nat.pow_le_pow_right (by decide) (Nat.le_trans info.2.1 hw))
    by_cases fail : u=binary ∧ 2^s*k<n^a
    · have bad : ¬ P n k := fun f => Nat.not_le_of_lt fail.2 (h fail.1 n k hn f)
      cases z.pos <;> simp [bad,fail,refused,meaning]
    cases z.pos
    · simp only [if_neg fail,Bool.false_eq_true,if_false,meaning]
      rw [if_neg (show 2*n+1≠1 by omega),
          if_neg (show (2*n+1)%2≠0 by omega),show (2*n+1)/2=n by omega,
          show 2^L-(2^L-k)=k by omega]
    simp only [if_neg fail,if_true,meaning]
    rw [if_neg (show 2*n≠0 by omega),if_neg (show 2*n≠1 by omega),
        if_pos (show (2*n)%2=0 by omega),show 2*n/2=n by omega]

theorem score_bits (z : Lit) (hw : z.word.length≤L) :
    (compile u L a s z).2 ≤ 2^L := by
  unfold compile
  cases e : parse u z.word with
  | none => exact Nat.zero_le _
  | some p =>
    obtain ⟨n,k⟩ := p
    have le : k≤2^L := Nat.le_trans (Nat.le_of_lt (in_width k))
      (Nat.pow_le_pow_right (by decide) (Nat.le_trans (parsed_size e).2.1 hw))
    by_cases e : u=binary ∧ 2^s*k<n^a
    · simp [e,refused]
    cases z.pos <;> simp [e,le,Nat.sub_le]

theorem unary_key (z : Lit) (hw : z.word.length≤L) :
    (compile unary L a s z).1 ≤ 2*L+1 := by
  unfold compile
  cases e : parse unary z.word with
  | none => cases z.pos <;> simp [refused] <;> omega
  | some p =>
    obtain ⟨n,k⟩ := p
    have le := (parsed_size e).2.2.1 rfl
    cases z.pos <;> simp <;> omega

theorem binary_key (z : Lit) (L a s : Nat) :
    (compile binary L a s z).1 ≤ 1 ∨
    ∃ n k : Nat, (compile binary L a s z).1 ≤ 2*n+1 ∧
      n^a≤2^s*k ∧ width n+width k≤z.word.length := by
  unfold compile
  cases e : parse binary z.word with
  | none => left; cases z.pos <;> simp [refused]
  | some p =>
    obtain ⟨n,k⟩ := p
    have le := (parsed_size e).2.2.2 rfl
    by_cases low : 2^s*k<n^a
    · left; cases z.pos <;> simp [low,refused]
    right; refine ⟨n,k,?_,by omega,le⟩
    cases z.pos <;> simp [low] <;> omega

-- 每个前缀重新生成具体残电路的原始归约输出。级数参数不向归约泄露。
def lines (C : Circuit) (F : Ask) (u : Mode) (L a s : Nat) (_ : Nat) (x : Bits) :=
  (F (restrict C x)).map (compile u L a s)
def lengthBound (C : Circuit) (F : Ask) (L : Nat) :=
  ∀ B : Circuit, size B≤size C → ∀ z∈F B, z.word.length≤L

theorem lines_ok (C : Circuit) (F : Ask) (h : Reduces P u F) (lo : Low P u a s)
    (bound : lengthBound C F L) (j : Nat) (hj : j≤C.vars) (x : Bits) (hx : x.length=j) :
    feasible C.vars (test C) x ↔
      SomeP (fun r => meaning P L r.1 r.2) (lines C F u L a s j x) := by
  rw [restrict_ok C x (by omega), h]
  constructor
  · rintro ⟨z,hz,tz⟩
    have small := bound _ (size_restrict C x) z hz
    exact ⟨_,List.mem_map.mpr ⟨z,hz,rfl⟩,(compiled_ok lo z small).mp tz⟩
  rintro ⟨r,hr,er⟩
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
  have small := bound _ (size_restrict C x) z hz
  exact ⟨z,hz,(compiled_ok lo z small).mpr er⟩
end SizeGate
#print axioms SizeGate.compiled_ok
#print axioms SizeGate.meaning_mono
#print axioms SizeGate.lines_ok
