-- SPDX-License-Identifier: MIT
import HammingMaxMin

/-!
单次精确数值读回自适应询问的真实回答串。
一次 Σ₂ 询问的谓词写成 U → V → Bool，取 V=Unit 即为 NP 询问。
Plan 显式保留每一步的两个后继，因而询问可以依赖全部历史。
-/
namespace PuzzleLogic
open SwitchCost

variable {U V P W : Type} {r : Rules P W} {K n a : Nat}

def restVec {A : Type} (z : Fin (n+1) → A) : Fin n → A := fun i => z i.succ

def pushVec {A : Type} (u : A) (tail : Fin n → A) : Fin (n+1) → A := Fin.cases u tail

@[simp] theorem head_push {A : Type} (u : A) (t : Fin n → A) : pushVec u t 0=u := rfl
@[simp] theorem rest_push {A : Type} (u : A) (t : Fin n → A) : restVec (pushVec u t)=t := by
  funext i
  simp [restVec,pushVec]

theorem join_rest {A : Type} (z : Fin (n+1) → A) : pushVec (z 0) (restVec z)=z := by
  funext i
  exact Fin.cases rfl (fun _ => by simp [pushVec,restVec]) i

def rank : {n : Nat} → Bits n → Nat
  | 0,_ => 0
  | k+1,z => (if z 0 then 2^k else 0) + rank (restVec z)

def unrank : (n : Nat) → Nat → Bits n
  | 0,_ => zeros 0
  | k+1,i => if i<2^k then pushVec false (unrank k i)
    else pushVec true (unrank k (i-2^k))

def maxAnswer (n : Nat) := 2^n-1

theorem rank_lt (z : Bits n) : rank z < 2^n := by
  induction n with
  | zero => exact Nat.zero_lt_succ _
  | succ n ih =>
    have := ih (restVec z)
    rw [rank,Nat.pow_succ]
    split <;> omega

theorem rank_le (z : Bits n) : rank z ≤ maxAnswer n := by
  unfold maxAnswer
  have := rank_lt z
  omega

@[simp] theorem unrank_rank (z : Bits n) : unrank n (rank z)=z := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    have lo := rank_lt (restVec z)
    have src := join_rest z
    rw [rank,unrank]
    cases e : z 0
    · rw [e] at src
      simp [lo,ih,src]
    · rw [e] at src
      have hi : ¬2^n+rank (restVec z)<2^n := by omega
      have sub : 2^n+rank (restVec z)-2^n=rank (restVec z) := by omega
      simp [hi,sub,ih,src]

inductive Plan (U V : Type) : Nat → Type where
  | done : Plan U V 0
  | node {k : Nat} (test : U → V → Bool) (next : Bool → Plan U V k) : Plan U V (k+1)

def nodes : {k : Nat} → Plan U V k → Nat
  | 0,.done => 0
  | _+1,.node _ g => 1 + nodes (g false) + nodes (g true)

theorem nodes_size (p : Plan U V n) : nodes p + 1 = 2^n := by
  induction p with
  | done => rfl
  | node _ _ ih =>
    rw [nodes,Nat.pow_succ]
    have := ih false
    have := ih true
    omega

-- 这是数学上的回答串。输出给拼图归约的函数 verifyPlan 不调用它。
noncomputable def answerBit (test : U → V → Bool) : Bool :=
  @decide (∃ u, ∀ v, test u v=true) (Classical.propDecidable _)

theorem answer_yes (test : U → V → Bool) :
    answerBit test=true ↔ ∃ u, ∀ v, test u v=true := by
  simp [answerBit]

noncomputable def honest : {k : Nat} → Plan U V k → Bits k
  | 0,.done => zeros 0
  | _+1,.node test g =>
      pushVec (answerBit test) (honest (g (answerBit test)))

def verifyPlan : {k : Nat} → Plan U V k → Bits k → (Fin k → U) → (Fin k → V) → Bool
  | 0,.done,_,_,_ => true
  | _+1,.node test g,z,u,v => (!z 0 || test (u 0) (v 0)) &&
      verifyPlan (g (z 0)) (restVec z) (restVec u) (restVec v)

def Supported (p : Plan U V n) (z : Bits n) (u : Fin n → U) : Prop :=
  ∀ v, verifyPlan p z u v=true

theorem supported_node (test : U → V → Bool) (g : Bool → Plan U V n)
    (z : Bits (n+1)) (u : Fin (n+1) → U) (v0 : V) :
    Supported (.node test g) z u ↔
    (z 0=true → ∀ v, test (u 0) v=true) ∧
      Supported (g (z 0)) (restVec z) (restVec u) := by
  constructor
  · intro yes
    constructor
    · intro bit v
      have h := yes (fun _ => v)
      simp [verifyPlan,bit] at h
      exact h.1
    intro vs
    have h := yes (pushVec v0 vs)
    simp [verifyPlan] at h
    exact h.2
  rintro ⟨one,tail⟩ vs
  have h := tail (restVec vs)
  rw [verifyPlan,h,Bool.and_true]
  cases z0 : z 0
  · rfl
  simp [one z0]

theorem honest_supported (p : Plan U V n) (u0 : U) (v0 : V) :
    ∃ u, Supported p (honest p) u := by
  induction p with
  | done => exact ⟨fun i => Fin.elim0 i, fun _ => rfl⟩
  | node test g ih =>
    obtain ⟨tail,h⟩ := ih (answerBit test)
    have step : ∃ val, answerBit test=true → ∀ v, test val v=true := by
      by_cases ans : answerBit test=true
      · obtain ⟨u,ok⟩ := (answer_yes test).mp ans
        exact ⟨u,fun _ => ok⟩
      exact ⟨u0,fun x => False.elim (ans x)⟩
    obtain ⟨u,ok⟩ := step
    refine ⟨pushVec u tail,(supported_node _ _ _ _ v0).mpr ?_⟩
    simp only [honest,head_push,rest_push]
    exact ⟨ok,h⟩

theorem honest_largest (p : Plan U V n) (v0 : V) (z : Bits n) (u : Fin n → U)
    (good : Supported p z u) : rank z ≤ rank (honest p) := by
  induction p with
  | done => exact Nat.le_refl _
  | @node k test g ih =>
    obtain ⟨head,tail⟩ := (supported_node _ _ z u v0).mp good
    have step := ih (z 0) (restVec z) (restVec u) tail
    have high := rank_lt (restVec z)
    simp only [honest,rank,head_push,rest_push]
    by_cases e : z 0=answerBit test
    · rw [e] at step ⊢
      exact Nat.add_le_add_left step _
    have no : z 0=false := by
      cases h : z 0
      · rfl
      exact False.elim (e (h.trans ((answer_yes test).mpr ⟨u 0,head h⟩).symm))
    have yes : answerBit test=true := by
      cases h : answerBit test
      · exact False.elim (e (no.trans h.symm))
      rfl
    rw [no,if_pos yes]
    simp
    omega

-- 对数次 NP 询问。取所有声称“是”的证书，费用是回答串整数的反码。
abbrev Claims (U : Type) (n : Nat) := Bits n × (Fin n → U)
def positive (p : Plan U Unit n) (x : Claims U n) :=
  verifyPlan p x.1 x.2 (fun _ => ())=true
def reversedRank (x : Claims U n) := maxAnswer n-rank x.1

theorem positive_supported (p : Plan U Unit n) (x : Claims U n) :
    positive p x ↔ Supported p x.1 x.2 := by
  constructor
  · intro h v
    have eq : v=(fun _ => ()) := funext fun _ => rfl
    rw [eq]
    exact h
  exact fun h => h _

theorem transcriptMin (p : Plan U Unit n) (u0 : U) :
    Parses (positive p) reversedRank (maxAnswer n-rank (honest p)) := by
  obtain ⟨u,ok⟩ := honest_supported p u0 ()
  refine ⟨⟨(honest p,u),(positive_supported _ _).mpr ok,rfl⟩,?_⟩
  intro x hx
  have := honest_largest p () x.1 x.2 ((positive_supported p x).mp hx)
  unfold reversedRank
  omega

def readMin (n K d : Nat) := unrank n (maxAnswer n-unprice K d)

theorem singleMetric (p : Plan U Unit n) (u0 : U)
    {b : Bits (maxAnswer n) → P}
    (a : Embed r (price (maxAnswer n) (positive p) reversedRank) K b)
    {d : Nat} (oracle : Exact r (b (zeros (maxAnswer n))) d) :
    readMin n K d=honest p := by
  have opt := transcriptMin p u0
  obtain ⟨x,ok,_⟩ := opt.1
  have val := metricMin a (fun z _ => Nat.sub_le _ _) ⟨x,ok⟩ opt oracle
  unfold readMin
  rw [val,show maxAnswer n-(maxAnswer n-rank (honest p))=rank (honest p) by
    have := rank_le (honest p); omega,unrank_rank]

-- 对数次 Σ₂ 询问。先把回答串和所有外层证书压成一段普通比特串。
abbrev HistSize (n a : Nat) := n+a*n
def pack (z : Bits n) (u : Fin n → Bits a) : Bits (HistSize n a) :=
  cat z (flatten _ _ u)
def proposed (n a : Nat) (x : Bits (HistSize n a)) := headPart n (a*n) x
def claimsOf (n a : Nat) (x : Bits (HistSize n a)) :=
  unflatten a n (tailPart n (a*n) x)

@[simp] theorem unpackZ (z : Bits n) (u : Fin n → Bits a) :
    proposed n a (pack z u)=z := by simp [proposed,pack]
@[simp] theorem unpackU (z : Bits n) (u : Fin n → Bits a) :
    claimsOf n a (pack z u)=u := by simp [claimsOf,pack]

def reward (p : Plan (Bits a) V n) (x : Bits (HistSize n a)) (v : Fin n → V) : Nat :=
  if verifyPlan p (proposed n a x) (claimsOf n a x) v then rank (proposed n a x) else 0

theorem rewardSmall (p : Plan (Bits a) V n) (x : Bits (HistSize n a)) (v : Fin n → V) :
    reward p x v ≤ maxAnswer n := by
  unfold reward
  split
  · exact rank_le _
  exact Nat.zero_le _

theorem transcriptMaxMin (p : Plan (Bits a) V n) (v0 : V) :
    MaxMin free (reward p) (rank (honest p)) := by
  constructor
  · intro x
    by_cases ok : Supported p (proposed n a x) (claimsOf n a x)
    · refine ⟨fun _ => v0,trivial,?_⟩
      rw [reward,if_pos (ok _)]
      exact honest_largest p v0 _ _ ok
    have bad : ∃ v, verifyPlan p (proposed n a x) (claimsOf n a x) v ≠ true := by
      simpa [Supported] using ok
    obtain ⟨v,wrong⟩ := bad
    exact ⟨v,trivial,by rw [reward,if_neg wrong]; omega⟩
  obtain ⟨u,ok⟩ := honest_supported p (zeros a) v0
  refine ⟨pack (honest p) u,?_⟩
  intro v _
  simp [reward,ok v]

def readMax (n K d : Nat) := unrank n (unprice K d)

theorem worstMetric (p : Plan (Bits a) V n) (v0 : V)
    {b : Bits (InputSize (HistSize n a) (maxAnswer n)) → P} {C : P → Prop}
    (e : Embed r (matrix (maxAnswer n) free (reward p)) K b)
    (cube : Cube (fun w : Repeated (HistSize n a) (maxAnswer n) =>
      b (askPrice _ _ w)) C) {d : Nat} (oracle : Worst r C d) :
    readMax n K d=honest p := by
  have val := metricMaxMin e cube (fun x v _ => rewardSmall p x v)
    (fun _ => ⟨fun _ => v0,trivial⟩) (transcriptMaxMin p v0) oracle
  rw [readMax,val,unrank_rank]

theorem query_sizes (n a B : Nat) (p : Plan (Bits a) V n) (logCap : 2^n≤B) :
    nodes p < B ∧ maxAnswer n ≤ B ∧
    InputSize (HistSize n a) (maxAnswer n) ≤ (2*B+1)*(n+a*n)+B := by
  have e := nodes_size p
  have d : maxAnswer n≤B := by unfold maxAnswer; omega
  refine ⟨by omega,d,?_⟩
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) d

#print axioms unrank_rank
#print axioms honest_supported
#print axioms honest_largest
#print axioms singleMetric
#print axioms transcriptMaxMin
#print axioms worstMetric
#print axioms query_sizes
end PuzzleLogic
