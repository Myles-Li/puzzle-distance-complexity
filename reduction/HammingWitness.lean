-- SPDX-License-Identifier: MIT
import HammingCode

/-! 上界中的有界解一律改成固定长度普通比特串。
    路径是内层证书，允许多种编码。盘是外层计数对象，规范编码由 HammingCode 保证。 -/
namespace PuzzleLogic
open SwitchCost Physical
variable {n L K : Nat} {β : Pos n}

def PathSize (n : Nat) : Nat → Nat
  | 0 => 0
  | L+1 => 1+((n+n)+PathSize n L)

theorem path_width (n L : Nat) : PathSize n L = (1+(n+n))*L := by
  induction L with
  | zero => rfl
  | succ k ih => rw [PathSize,Nat.mul_succ,ih]; omega

def writePath (β : Pos n) : (L : Nat) → List (Pos n) → Bits (PathSize n L)
  | 0,_ => zeros 0
  | L+1,[] => cat zero1 (zeros ((n+n)+PathSize n L))
  | L+1,p::ps => cat one1 (cat ((posCode β).write p) (writePath β L ps))

def unpackPath (β : Pos n) : (L : Nat) → Bits (PathSize n L) → List (Pos n)
  | 0,_ => []
  | L+1,z =>
    let rest := tailPart 1 ((n+n)+PathSize n L) z
    if headPart 1 ((n+n)+PathSize n L) z 0
    then (posCode β).read (headPart (n+n) (PathSize n L) rest) ::
      unpackPath β L (tailPart (n+n) (PathSize n L) rest)
    else []

theorem unpack_length (β : Pos n) (L : Nat) (z : Bits (PathSize n L)) :
    (unpackPath β L z).length≤L := by
  induction L with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [unpackPath]
    dsimp only
    split
    · rw [List.length_cons]
      exact Nat.succ_le_succ (ih _)
    exact Nat.zero_le _

theorem unpack_correct (β : Pos n) (L : Nat) (w : List (Pos n)) (h : w.length≤L) :
    unpackPath β L (writePath β L w)=w := by
  induction L generalizing w with
  | zero =>
    have eq := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h)
    rw [eq]; rfl
  | succ k ih =>
    cases w with
    | nil => simp [writePath,unpackPath,zero1,bit]
    | cons p qs =>
      have small := Nat.le_of_succ_le_succ h
      simp only [writePath,unpackPath,cat_head,cat_tail,Codec.correct,ih qs small]
      rfl

def IsPath (β : Pos n) (L : Nat) (A : Board n) (z : Bits (PathSize n L)) : Bool :=
  (checkBoard β A (unpackPath β L z)).1

def Pass (β : Pos n) (L : Nat) (A : Board n) (K : Nat)
    (z : Bits (PathSize n L)) : Bool :=
  IsPath β L A z && decide ((unpackPath β L z).length ≤ K)

def Better (β : Pos n) (L : Nat) (A : Board n) (K : Nat)
    (z : Bits (PathSize n L)) : Bool :=
  IsPath β L A z && decide ((unpackPath β L z).length < K)

theorem pass_iff (β : Pos n) (L : Nat) (A : Board n) (K : Nat)
    (z : Bits (PathSize n L)) :
    Pass β L A K z=true ↔
      (ordinary β).valid A (unpackPath β L z) ∧ (unpackPath β L z).length≤K := by
  simp only [Pass,IsPath,Bool.and_eq_true,decide_eq_true_eq,checkBoard_iff]

theorem withinBits (cap : Cap (ordinary β) L) (A : Board n) (K : Nat) :
    Within (ordinary β) A K ↔ ∃ z, Pass β L A K z=true := by
  rw [Within.limit cap]
  constructor
  · rintro ⟨w,h,l,k⟩
    exact ⟨writePath β L w,by rw [pass_iff,unpack_correct β L _ l]; exact ⟨h,k⟩⟩
  rintro ⟨z,ok⟩
  have yes := (pass_iff _ _ _ _ _).mp ok
  exact ⟨_,yes.1,unpack_length _ _ _,yes.2⟩

theorem reachBits (cap : Cap (ordinary β) L) (A : Board n) :
    Reach (ordinary β) A ↔ ∃ z, IsPath β L A z=true := by
  constructor
  · intro h
    obtain ⟨z,t⟩ := (withinBits cap _ _).mp (cap A h)
    exact ⟨z,(Bool.and_eq_true _ _).mp t |>.1⟩
  rintro ⟨z,h⟩
  exact ⟨_,(checkBoard_iff β _ _).mp h⟩

theorem shorterBits (cap : Cap (ordinary β) L) (A : Board n) (K : Nat) :
    (∃ w, (ordinary β).valid A w ∧ (ordinary β).size w<K) ↔
    ∃ z, Better β L A K z=true := by
  rw [shorter_limit cap]
  simp only [Better,IsPath,Bool.and_eq_true,decide_eq_true_eq,checkBoard_iff]
  constructor
  · rintro ⟨w,h,l,k⟩
    exact ⟨writePath β L w,by rw [unpack_correct β L _ l]; exact ⟨h,k⟩⟩
  rintro ⟨z,h,k⟩
  exact ⟨_,h,unpack_length _ _ _,k⟩

theorem exactBits (cap : Cap (ordinary β) L) (A : Board n) (K : Nat) :
    Exact (ordinary β) A K ↔ (∃ z, Pass β L A K z=true) ∧ ¬∃ z, Better β L A K z=true := by
  rw [Exact.dp,withinBits cap,shorterBits cap]

theorem nonoptimalBits (cap : Cap (ordinary β) L) (A : Board n) (w : List (Pos n)) :
    ¬Optimal (ordinary β) A w ↔
      (checkBoard β A w).1 ≠ true ∨ ∃ z, Better β L A w.length z=true := by
  rw [Optimal.complement,shorterBits cap,←checkBoard_iff]
  rfl

/-- 含补全盘和可达证书的全称字符串。一旦不是合规可达补全，马上接受。 -/
abbrev ChallengeSize (n L : Nat) := CodeSize n+PathSize n L

def response (β : Pos n) (L : Nat) (p q : Board n) (K : Nat)
    (c : Bits (ChallengeSize n L)) (z : Bits (PathSize n L)) : Bool :=
  let board := (boardCode β).read (headPart (CodeSize n) (PathSize n L) c)
  let walk := tailPart (CodeSize n) (PathSize n L) c
  !(filledTest p q board && IsPath β L board walk) || Pass β L board K z

theorem worstBits (cap : Cap (ordinary β) L) (p q : Board n) (K : Nat) :
    WorstLE (ordinary β) (Filled p q) K ↔ ∀ c, ∃ z, response β L p q K c z=true := by
  constructor
  · intro h c
    let A := (boardCode β).read (headPart (CodeSize n) (PathSize n L) c)
    let u := tailPart (CodeSize n) (PathSize n L) c
    by_cases v : (filledTest p q A && IsPath β L A u)=true
    · obtain ⟨a,w⟩ := (Bool.and_eq_true _ _).mp v
      have go := h A ((filledTest_iff _ _ _).mp a) ((reachBits cap _).mpr ⟨u,w⟩)
      obtain ⟨z,yes⟩ := (withinBits cap _ _).mp go
      exact ⟨z,by simp only [response]; exact (Bool.or_eq_true _ _).mpr (.inr yes)⟩
    refine ⟨zeros _,?_⟩
    simp only [response]
    exact (Bool.or_eq_true _ _).mpr (.inl (by
      change (!(filledTest p q A && IsPath β L A u))=true
      cases e : filledTest p q A && IsPath β L A u
      · rfl
      exact False.elim (v e)))
  intro h A a r
  obtain ⟨u,w⟩ := (reachBits cap _).mp r
  obtain ⟨z,ok⟩ := h (cat ((boardCode β).write A) u)
  have good := (filledTest_iff _ _ _).mpr a
  simp [response,Codec.correct,good,w] at ok
  exact (withinBits cap _ _).mpr ⟨z,ok⟩

theorem overBits (cap : Cap (ordinary β) L) (p q : Board n) (K : Nat) :
    ¬WorstLE (ordinary β) (Filled p q) K ↔
      ∃ c, ∀ z, response β L p q K c z ≠ true := by
  rw [worstBits cap]
  simp

theorem worstExactBits (cap : Cap (ordinary β) L) (p q : Board n) (K : Nat) :
    Worst (ordinary β) (Filled p q) K ↔
      (∀ c, ∃ z, response β L p q K c z=true) ∧
      (K=0 ∨ ∃ c, ∀ z, response β L p q (K-1) c z ≠ true) := by
  rw [Worst.dp,worstBits cap,overBits cap]

theorem countPassBits (cap : Cap (ordinary β) L) (p q : Board n) (K k : Nat) :
    Number (fun A => Filled p q A ∧ Reach (ordinary β) A ∧ Within (ordinary β) A K) k ↔
    Number (fun z => (boardCode β).test z=true ∧
      filledTest p q ((boardCode β).read z)=true ∧
      ∃ w, Pass β L ((boardCode β).read z) K w=true) k := by
  rw [←(boardCode β).counts]
  have cut (A : Board n) : Reach (ordinary β) A ∧ Within (ordinary β) A K ↔
      Within (ordinary β) A K := by
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨w,ok,_⟩ := h
    exact ⟨w,ok⟩
  simp only [cut,filledTest_iff,←withinBits cap]

theorem countFailBits (cap : Cap (ordinary β) L) (p q : Board n) (K k : Nat)
    (test : Board n → Bool) (spec : ∀ A, test A=true ↔ Reach (ordinary β) A) :
    Number (fun A => Filled p q A ∧ Reach (ordinary β) A ∧ ¬Within (ordinary β) A K) k ↔
    Number (fun z => (boardCode β).test z=true ∧
      filledTest p q ((boardCode β).read z)=true ∧ test ((boardCode β).read z)=true ∧
      ∀ w, Pass β L ((boardCode β).read z) K w ≠ true) k := by
  rw [←(boardCode β).counts]
  simp only [withinBits cap,filledTest_iff,spec,not_exists]

#print axioms path_width
#print axioms unpack_correct
#print axioms unpack_length
#print axioms withinBits
#print axioms exactBits
#print axioms nonoptimalBits
#print axioms worstBits
#print axioms overBits
#print axioms worstExactBits
#print axioms countPassBits
#print axioms countFailBits
end PuzzleLogic
