-- SPDX-License-Identifier: MIT
-- 图断开判定的上界。给定统一长度上限，二分外至多两次附加询问，询问使用两个定长位串。
import TileCorner
import HammingWitness
import HammingTranscript
namespace TileNet.Ends
open SwitchCost Physical TileCharge PuzzleLogic Separation Tie
variable {n L k : Nat} {β : Pos n} {A : Board n}

def relation (j : Bool) : Pos n → List (Pos n) → List (Pos n) → Prop :=
  if j then Opposite else Mixed

def test (β : Pos n) (j : Bool) (w u : List (Pos n)) :=
  let p := front β w==front β u
  let q := back β w==back β u
  if j then !p && !q else p != q

theorem test_ok (β : Pos n) (j : Bool) (w u : List (Pos n)) :
    test β j w u=true ↔ relation j β w u := by
  cases j <;> simp only [test,relation,if_true,Bool.false_eq_true,if_false,Opposite,Mixed] <;>
    cases front β w <;> cases front β u <;> cases back β w <;> cases back β u <;> decide

def check (β : Pos n) (L : Nat) (A : Board n) (j : Bool) (k : Nat)
    (x y : Bits (PathSize n L)) :=
  Pass β L A k x && Pass β L A k y && test β j (unpackPath β L x) (unpackPath β L y)

theorem checked (cap : Cap (ordinary β) L) (opt : Exact (ordinary β) A k) (j : Bool) :
    PairAt β A k (relation j) ↔ ∃ x y, check β L A j k x y=true := by
  simp only [check,Bool.and_eq_true,pass_iff,test_ok]
  constructor
  · rintro ⟨w,u,m,a,b,c,t⟩
    have low : k≤L := opt.threshold.mp (cap A ⟨_,m⟩)
    refine ⟨writePath β L w,writePath β L u,?_⟩
    rw [unpack_correct _ _ _ (by omega),unpack_correct _ _ _ (by omega)]
    exact ⟨⟨⟨m,Nat.le_of_eq b⟩,a,Nat.le_of_eq c⟩,t⟩
  rintro ⟨x,y,⟨⟨m,b⟩,a,c⟩,t⟩
  exact ⟨_,_,m,a,Nat.le_antisymm b (opt.2 _ m),Nat.le_antisymm c (opt.2 _ a),t⟩

def read (L : Nat) (dist : Nat → Bool) (ask : Bool → Nat → Bool) : Bool × Nat :=
  let r := valueOrNone dist L
  match r.1 with
  | none => (false,r.2.length)
  | some k => (ask true k && !(ask false k),r.2.length+2)

theorem read_spec (c : Corner β) (b : A β=β) (cap : Cap (ordinary β) L)
    (dist : Nat → Bool) (ask : Bool → Nat → Bool)
    (length : ∀ k, dist k=true ↔ ∃ x, Pass β L A k x=true)
    (pair : ∀ j k, ask j k=true ↔ ∃ x y, check β L A j k x y=true) :
    ((read L dist ask).1=true ↔ Disconnected β A) ∧
    (read L dist ask).2≤L.log2+4 := by
  obtain ⟨value,cost⟩ := totalRead cap A dist (fun k => (length k).trans (withinBits cap A k).symm)
  unfold read
  cases e : (valueOrNone dist L).1 with
  | none =>
    rw [e] at value
    change ¬Reach (ordinary β) A at value
    have no : ¬Disconnected β A := fun ⟨w,h,_⟩ => value ⟨_,h.1⟩
    simp [e,no]
    omega
  | some d =>
    rw [e] at value
    change Exact (ordinary β) A d at value
    have positive := (pair true d).trans (checked cap value true).symm
    have negative := (pair false d).trans (checked cap value false).symm
    have spec := (two_tests c b value).trans ((and_congr positive (not_congr negative)).symm)
    simp only [e,Bool.and_eq_true]
    constructor
    · simpa using spec.symm
    omega

#print axioms checked
#print axioms read_spec
end TileNet.Ends


