-- SPDX-License-Identifier: MIT
import HammingTranscript
import HammingWitness
import HammingResults

/-! 用有界走法的显式编码验证“存在指定首步的最短解”和“所有最短解均如此”。
    共同首步的全称证书还带一条参考路径。回应路径必须不长于参考路径。 -/
namespace PuzzleLogic
open SwitchCost
open Physical (Pos Board emb sideStep)
variable {n L k : Nat} {β : Pos n} {A : Board n} {w : List (Pos n)}

def startsTest (i : Bool) : List (Pos n) → Bool
  | [] => false
  | q::_ => decide (emb (turn q)=sideStep i)

theorem startsTest_iff (i : Bool) (w : List (Pos n)) :
    startsTest i w=true ↔ Starts w i := by
  rw [starts_iff]
  cases w <;> simp [startsTest]
  exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨_,h,e⟩ => e.symm ▸ h⟩

def dirTest (β : Pos n) (L : Nat) (A : Board n) (k : Nat) (i want : Bool)
    (z : Bits (PathSize n L)) :=
  Pass β L A k z && (startsTest i (unpackPath β L z)==want)

theorem dirTest_iff (β : Pos n) (L : Nat) (A : Board n) (k : Nat) (i want : Bool)
    (z : Bits (PathSize n L)) :
    dirTest β L A k i want z=true ↔
      (ordinary β).valid A (unpackPath β L z) ∧
        (unpackPath β L z).length≤k ∧ startsTest i (unpackPath β L z)=want := by
  simp only [dirTest,Bool.and_eq_true,pass_iff,beq_iff_eq,and_assoc]

theorem dirBits (cap : Cap (ordinary β) L) (e : Exact (ordinary β) A k) (i want : Bool) :
    (∃ w, Optimal (ordinary β) A w ∧ startsTest i w=want) ↔
      ∃ z, dirTest β L A k i want z=true := by
  constructor
  · rintro ⟨w,opt,b⟩
    have len : w.length=k := (e.optimal opt.1).mp opt
    have small : w.length≤L := (opt.2.threshold).mp (cap A ⟨w,opt.1⟩)
    exact ⟨writePath β L w,by
      rw [dirTest_iff,unpack_correct _ _ _ small]
      exact ⟨opt.1,Nat.le_of_eq len,b⟩⟩
  rintro ⟨z,ok⟩
  obtain ⟨v,len,b⟩ := (dirTest_iff _ _ _ _ _ _ _).mp ok
  exact ⟨_,(e.optimal v).mpr (Nat.le_antisymm len (e.2 _ v)), b⟩

theorem viaBits (cap : Cap (ordinary β) L) (e : Exact (ordinary β) A k) (i : Bool) :
    Via β A i ↔ ∃ z, dirTest β L A k i true z=true := by
  rw [←dirBits cap e]
  simp only [Via,startsTest_iff]

theorem mustBits (cap : Cap (ordinary β) L) (e : Exact (ordinary β) A k) (i : Bool) :
    Must β A i ↔ ¬∃ z, dirTest β L A k i false z=true := by
  rw [←dirBits cap e]
  obtain ⟨w,ok,_⟩ := e.value
  constructor
  · rintro u ⟨x,v,b⟩
    have z := (startsTest_iff _ _).mpr (u.2 _ v)
    rw [b] at z
    contradiction
  intro u
  refine ⟨⟨w,ok⟩,?_⟩
  intro x v
  rw [← startsTest_iff]
  cases b : startsTest i x
  · exact False.elim (u ⟨x,v,b⟩)
  rfl


/- want=true 时询问存在性，want=false 时寻找反例并取反。 -/
def readDirection (L : Nat) (want : Bool) (dist ask : Nat → Bool) : Bool × Nat :=
  let t := valueOrNone dist L
  match t.1 with
  | none => (false,t.2.length)
  | some k => (want==ask k,t.2.length+1)

theorem readDirection_spec (cap : Cap (ordinary β) L) (A : Board n) (i want : Bool)
    (dist ask : Nat → Bool)
    (bounds : ∀ k, dist k=true ↔ ∃ z, Pass β L A k z=true)
    (queries : ∀ k, ask k=true ↔ ∃ z, dirTest β L A k i want z=true) :
    ((readDirection L want dist ask).1=true ↔ if want then Via β A i else Must β A i) ∧
      (readDirection L want dist ask).2≤L.log2+3 := by
  obtain ⟨value,cost⟩ := totalRead cap A dist (fun k => (bounds k).trans (withinBits cap A k).symm)
  unfold readDirection
  cases e : (valueOrNone dist L).1 with
  | none =>
    rw [e] at value
    change ¬Reach (ordinary β) A at value
    have no : ¬Via β A i := fun ⟨w,h,_⟩ => value ⟨w,h.1⟩
    have non : ¬Must β A i := fun h => value h.1
    simp [e,no,non]
    omega
  | some d =>
    rw [e] at value
    change Exact (ordinary β) A d at value
    cases want
    · rw [show Must β A i ↔ ¬ask d=true by rw [queries,mustBits cap value]]
      simp [e]
      omega
    rw [show Via β A i ↔ ask d=true by rw [queries,viaBits cap value]]
    simp [e]
    omega


def commonTest (β : Pos n) (L : Nat) (p q : Board n) (i : Bool)
    (c : Bits (ChallengeSize n L)) (z : Bits (PathSize n L)) : Bool :=
  let A := (boardCode β).read (headPart (CodeSize n) (PathSize n L) c)
  let u := tailPart (CodeSize n) (PathSize n L) c
  !(filledTest p q A && IsPath β L A u) ||
    dirTest β L A (unpackPath β L u).length i true z

theorem commonBits (cap : Cap (ordinary β) L) (p q : Board n) (i : Bool) :
    Common β (Filled p q) i ↔ ∀ c, ∃ z, commonTest β L p q i c z=true := by
  constructor
  · intro h c
    let A := (boardCode β).read (headPart (CodeSize n) (PathSize n L) c)
    let u := tailPart (CodeSize n) (PathSize n L) c
    by_cases v : (filledTest p q A && IsPath β L A u)=true
    · obtain ⟨a,w⟩ := (Bool.and_eq_true _ _).mp v
      have ref := (checkBoard_iff β A (unpackPath β L u)).mp w
      obtain ⟨x,opt,go⟩ := h A ((filledTest_iff _ _ _).mp a) ⟨_,ref⟩
      have small : x.length≤L := opt.2.threshold.mp (cap A ⟨_,ref⟩)
      refine ⟨writePath β L x,?_⟩
      apply (Bool.or_eq_true _ _).mpr
      right
      change dirTest β L A (unpackPath β L u).length i true (writePath β L x)=true
      rw [dirTest_iff,unpack_correct _ _ _ small]
      exact ⟨opt.1,opt.2.2 _ ref,(startsTest_iff _ _).mpr go⟩
    refine ⟨zeros _,?_⟩
    apply (Bool.or_eq_true _ _).mpr
    left
    change (!(filledTest p q A && IsPath β L A u))=true
    cases e : filledTest p q A && IsPath β L A u
    · rfl
    exact False.elim (v e)
  intro h A good reachable
  obtain ⟨k,e,small⟩ := Reach.minimum cap reachable
  obtain ⟨w,v,len⟩ := e.value
  change w.length=k at len
  have short : w.length≤L := Nat.le_trans (Nat.le_of_eq len) small
  let u := writePath β L w
  have decode : unpackPath β L u=w := unpack_correct β L w short
  have path : IsPath β L A u=true := by
    rw [IsPath,decode,checkBoard_iff]
    exact v
  obtain ⟨z,ok⟩ := h (cat ((boardCode β).write A) u)
  have valid := (filledTest_iff _ _ _).mpr good
  simp [commonTest,Codec.correct,valid,path,decode,len] at ok
  exact (viaBits cap e _).mpr ⟨z,ok⟩

def sharedTest (β : Pos n) (L : Nat) (p q : Board n)
    (pair : Bits (ChallengeSize n L+ChallengeSize n L)) (z : Bits (PathSize n L)) :=
  let m := ChallengeSize n L
  commonTest β L p q false (headPart m m pair) z ||
    commonTest β L p q true (tailPart m m pair) z

theorem sharedBits (cap : Cap (ordinary β) L) (p q : Board n) :
    (∃ i, Common β (Filled p q) i) ↔ ∀ c, ∃ z, sharedTest β L p q c z=true := by
  constructor
  · rintro ⟨i,h⟩ c
    have u := (commonBits cap p q i).mp h
    cases i
    · obtain ⟨z,ok⟩ := u (headPart _ _ c)
      exact ⟨z,(Bool.or_eq_true _ _).mpr (Or.inl ok)⟩
    obtain ⟨z,ok⟩ := u (tailPart _ _ c)
    exact ⟨z,(Bool.or_eq_true _ _).mpr (Or.inr ok)⟩
  intro h
  by_cases e : ∀ c, ∃ z, commonTest β L p q false c z=true
  · exact ⟨false,(commonBits cap p q false).mpr e⟩
  obtain ⟨left,no⟩ := Classical.not_forall.mp e
  refine ⟨true,(commonBits cap p q true).mpr ?_⟩
  intro right
  obtain ⟨z,yes⟩ := h (cat left right)
  simp only [sharedTest,cat_head,cat_tail,Bool.or_eq_true] at yes
  exact ⟨z,yes.resolve_left (fun u => no ⟨z,u⟩)⟩

#print axioms viaBits
#print axioms mustBits
#print axioms readDirection_spec
#print axioms commonBits
#print axioms sharedBits

end PuzzleLogic
