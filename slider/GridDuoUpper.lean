-- SPDX-License-Identifier: MIT
import GridDuoRead
import HammingCompass
import RunFinite

/-!
“某首步是每张可达补全盘上每条最短解的首步”的上界。
全称给盘和任意短路径。若该路径首步不符，就须提交严格更短的证书。
解长为零的已完成盘同样参与挑战。
-/
namespace Grid.Duo
open Physical PuzzleLogic SwitchCost
variable {n L : Nat} {β : Pos n}

def forceTest (β : Pos n) (L : Nat) (p q : Board n) (i : Bool)
    (c : Bits (ChallengeSize n L)) (z : Bits (PathSize n L)) : Bool :=
  let A := (boardCode β).read (headPart (CodeSize n) (PathSize n L) c)
  let u := tailPart (CodeSize n) (PathSize n L) c
  !(filledTest p q A && IsPath β L A u) ||
    (startsTest i (unpackPath β L u) || Better β L A (unpackPath β L u).length z)

theorem force_bits (cap : Cap (ordinary β) L) (p q : Board n) (i : Bool) :
    CommonMust β (Filled p q) i ↔ ∀ c, ∃ z, forceTest β L p q i c z=true := by
  constructor
  · intro all c
    let A := (boardCode β).read (headPart (CodeSize n) (PathSize n L) c)
    let u := tailPart (CodeSize n) (PathSize n L) c
    let w := unpackPath β L u
    by_cases v : (filledTest p q A && IsPath β L A u)=true
    · obtain ⟨a,e⟩ := (Bool.and_eq_true _ _).mp v
      have sol := (checkBoard_iff β A w).mp e
      have reach : Reach (ordinary β) A := ⟨w,sol⟩
      by_cases shorter : ∃ t, (ordinary β).valid A t ∧ (ordinary β).size t < w.length
      · obtain ⟨z,ok⟩ := (shorterBits cap A _).mp shorter
        exact ⟨z,(Bool.or_eq_true _ _).mpr (.inr ((Bool.or_eq_true _ _).mpr (.inr ok)))⟩
      have opt : Optimal (ordinary β) A w :=
        ⟨sol,⟨w,sol,Nat.le_refl _⟩,fun t good =>
          Nat.le_of_not_lt (fun less => shorter ⟨t,good,less⟩)⟩
      have first := (all A ((filledTest_iff _ _ _).mp a) reach).2 w opt
      exact ⟨zeros _,(Bool.or_eq_true _ _).mpr (.inr
        ((Bool.or_eq_true _ _).mpr (.inl ((startsTest_iff _ _).mpr first))))⟩
    refine ⟨zeros _,(Bool.or_eq_true _ _).mpr (.inl ?_)⟩
    change (!(filledTest p q A && IsPath β L A u))=true
    cases e : filledTest p q A && IsPath β L A u
    · rfl
    exact False.elim (v e)
  intro all A fill reach
  refine ⟨reach,?_⟩
  intro w opt
  have bound : w.length≤L := opt.2.threshold.mp (cap _ reach)
  let u := writePath β L w
  have decode : unpackPath β L u=w := unpack_correct _ _ _ bound
  have path : IsPath β L A u=true := by
    rw [IsPath,decode,checkBoard_iff]
    exact opt.1
  obtain ⟨z,ok⟩ := all (cat ((boardCode β).write A) u)
  have valid := (filledTest_iff _ _ _).mpr fill
  simp [forceTest,Codec.correct,valid,path,decode,startsTest_iff] at ok
  refine ok.resolve_right (fun shorter => ?_)
  obtain ⟨t,good,less⟩ := (shorterBits cap _ _).mpr ⟨z,shorter⟩
  exact Nat.not_lt_of_ge (opt.2.2 t good) less

def forceEither (β : Pos n) (L : Nat) (p q : Board n)
    (pair : Bits (ChallengeSize n L+ChallengeSize n L)) (z : Bits (PathSize n L)) : Bool :=
  let k := ChallengeSize n L
  forceTest β L p q false (headPart k k pair) z ||
    forceTest β L p q true (tailPart k k pair) z

theorem some_bits (cap : Cap (ordinary β) L) (p q : Board n) :
    (∃ i, CommonMust β (Filled p q) i) ↔ ∀ c, ∃ z, forceEither β L p q c z=true := by
  constructor
  · rintro ⟨i,hi⟩ c
    have yes := (force_bits cap p q i).mp hi
    cases i
    · obtain ⟨z,h⟩ := yes (headPart _ _ c)
      exact ⟨z,(Bool.or_eq_true _ _).mpr (.inl h)⟩
    obtain ⟨z,h⟩ := yes (tailPart _ _ c)
    exact ⟨z,(Bool.or_eq_true _ _).mpr (.inr h)⟩
  intro test
  by_cases e : ∀ c, ∃ z, forceTest β L p q false c z=true
  · exact ⟨false,(force_bits cap _ _ _).mpr e⟩
  obtain ⟨left,no⟩ := Classical.not_forall.mp e
  refine ⟨true,(force_bits cap _ _ _).mpr ?_⟩
  intro right
  obtain ⟨z,ok⟩ := test (cat left right)
  simp only [forceEither,cat_head,cat_tail,Bool.or_eq_true] at ok
  exact ⟨z,ok.resolve_left (fun yes => no ⟨z,yes⟩)⟩

#print axioms force_bits
#print axioms some_bits

theorem all_inputs (β : Pos n) (p q : Board n) (i : Bool) :
    let L := Sync.limit n
    L ≤ 2^64*(n+1)^3 ∧
    ChallengeSize n L = (n+n)*n*n + (1+(n+n))*L ∧
    (Common β (Filled p q) i ↔ ∀ c, ∃ z, commonTest β L p q i c z=true) ∧
    (CommonMust β (Filled p q) i ↔ ∀ c, ∃ z, forceTest β L p q i c z=true) ∧
    ((∃ d, Common β (Filled p q) d) ↔ ∀ c, ∃ z, sharedTest β L p q c z=true) ∧
    ((∃ d, CommonMust β (Filled p q) d) ↔ ∀ c, ∃ z, forceEither β L p q c z=true) := by
  have cap := (Sync.all_caps β).1
  exact ⟨Sync.polynomial _,congrArg (Nat.add (CodeSize n)) (path_width n _),
    commonBits cap _ _ _,force_bits cap _ _ _,sharedBits cap _ _,some_bits cap _ _⟩

#print axioms all_inputs

end Grid.Duo
