-- SPDX-License-Identifier: MIT
import GridOffer

/-!
三重重复码的唯一最近点。在每个三元组上，多数值唯一，
改选另一值至少多一处错位。逐位相加给出定量下界。
-/
namespace Grid.Valley
open PuzzleLogic SwitchCost
variable {m : Nat}

def choose (x y z : Bool) := if x=y then x else z

def copies (x : Bits m) := triple x x x

def decode (w : Bits (TripleSize m)) : Bits m := fun i =>
  choose (fstBlk m w i) (sndBlk m w i) (thdBlk m w i)

def noise (w : Bits (TripleSize m)) := distance w (copies (decode w))

@[simp] theorem decode_three (x y z : Bits m) :
    decode (triple x y z) = fun i => choose (x i) (y i) (z i) := by
  funext i
  simp only [decode,triple,fstBlk,sndBlk,thdBlk,cat_head,cat_tail]

@[simp] theorem decode_copies (x : Bits m) : decode (copies x) = x := by
  simp [copies,choose]

@[simp] theorem noise_copies (x : Bits m) : noise (copies x) = 0 := by
  simp [noise,ham_refl]

theorem copies_one (x y : Bits m) (e : copies x = copies y) : x=y := by
  simpa using congrArg decode e

theorem factor (x y : Bits m) : distance (copies x) (copies y) = 3*distance x y := by
  simp only [copies,triple,distance_cat]
  omega

theorem commute (x y : Bits m) : distance x y = distance y x := by
  have same : miss x y = miss y x := by
    funext i
    simp only [miss]
    cases x i <;> cases y i <;> rfl
  simp only [distance,same]

theorem triangle (x y z : Bits m) : distance x z ≤ distance x y + distance y z := by
  unfold distance count
  rw [← total_add]
  apply mono
  intro i
  simp only [miss]
  cases x i <;> cases y i <;> cases z i <;> decide

theorem nearest_three (x y z q : Bits m) :
    noise (triple x y z) + distance (decode (triple x y z)) q ≤
      distance (triple x y z) (copies q) := by
  rw [noise,decode_three]
  simp only [copies,triple,distance_cat]
  unfold distance count
  simp only [← total_add]
  apply mono
  intro i
  simp only [miss]
  cases x i <;> cases y i <;> cases z i <;> cases q i <;> decide

theorem nearest (w : Bits (TripleSize m)) (q : Bits m) :
    noise w + distance (decode w) q ≤ distance w (copies q) := by
  simpa only [tripleForm] using nearest_three (fstBlk m w) (sndBlk m w) (thdBlk m w) q

theorem one_error {w : Bits (TripleSize m)} {q : Bits m}
    (step : distance (copies q) w = 1) : decode w = q ∧ noise w = 1 := by
  rw [commute] at step
  have low := nearest w q
  have high := triangle (copies (decode w)) w (copies q)
  rw [factor,commute (copies (decode w)) w] at high
  change 3*distance (decode w) q ≤ noise w + distance w (copies q) at high
  have eq : decode w = q := ham_zero.mp (by omega)
  exact ⟨eq,by rw [noise,eq,step]⟩

#print axioms factor
#print axioms nearest
#print axioms one_error
end Grid.Valley
