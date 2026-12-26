-- SPDX-License-Identifier: MIT
import GridMiddleBoard

/-!
按实盘计数。每个不能延拓的原字恰给一个较贵盘，
每个较贵盘能唯一反读出该原字，完全忽略见证或走法的重数。
-/
namespace Grid.Duo.Middle
open Physical PuzzleLogic SwitchCost
variable {q r d : Nat}

def encoded (f : Statement q (Fin r)) (hd : 1≤d) (x : Bits q) : Board (offer f hd).n :=
  plate f hd (center d x)

theorem one (f : Statement q (Fin r)) (hd : 1≤d) (x y : Bits q)
    (eq : encoded f hd x=encoded f hd y) : x=y :=
  injective hd ((output f hd).2.2.one _ _ eq)

theorem bijection (f : Statement q (Fin r)) (hq : 1≤q) (hd : 1≤d)
    (A : Board (offer f hd).n) :
    high f hd A ↔ ∃ x, NoAnswer f x ∧ encoded f hd x=A := by
  constructor
  · intro h
    obtain ⟨w,rfl⟩ := (output f hd).2.2.onto A h.1
    have failure := (expensive f hq hd w).mp h
    exact ⟨read hd w,failure.2,congrArg (plate f hd) (Eq.symm failure.1)⟩
  rintro ⟨x,bad,rfl⟩
  exact (expensive f hq hd _).mpr ((no_center f hd x).mpr bad)

theorem tally (f : Statement q (Fin r)) (hq : 1≤q) (hd : 1≤d) (k : Nat) :
    Number (high f hd) k ↔ Number (NoAnswer f) k := by
  have push {j} (h : Number (NoAnswer f) j) : Number (high f hd) j := by
    obtain ⟨xs,⟨simple,all⟩,len⟩ := h
    refine ⟨xs.map (encoded f hd),⟨simple.map _ (one f hd),?_⟩,by rw [List.length_map,len]⟩
    intro A
    rw [List.mem_map,bijection f hq hd A]
    exact exists_congr fun x => and_congr (all x) Iff.rfl
  refine ⟨?_,push⟩
  intro num
  obtain ⟨_,have_n⟩ := bitsHaveNumber (NoAnswer f)
  rwa [num.unique (push have_n)]

theorem layer (f : Statement q (Fin r)) (hd : 1≤d) (x : Bits q) :
    let o := offer f hd
    Number (fun i => encoded f hd x i≠o.left i) (3*d*q) ∧
    Number (fun i => encoded f hd x i≠o.right i) (3*d*q) := by
  have value (b : Bool) := printed f hd (center d x) (fun _ => b)
  have zero := value false
  have one := value true
  rw [central,←Nat.mul_assoc] at zero one
  dsimp only
  rw [(endpoints f hd).1,(endpoints f hd).2]
  exact ⟨zero,one⟩

theorem scale (f : Statement q (Fin r)) (hd : 1≤d) (x y : Bits q) :
    Number (fun i => encoded f hd x i≠encoded f hd y i) (6*d*distance x y) := by
  have result := printed f hd (center d x) (center d y)
  rw [separation,←Nat.mul_assoc,←Nat.mul_assoc] at result
  exact result

theorem central_high (f : Statement q (Fin r)) (hq : 1≤q) (hd : 1≤d)
    {A : Board (offer f hd).n} (a : high f hd A) :
    Number (fun i => A i≠(offer f hd).left i) (3*d*q) ∧
    Number (fun i => A i≠(offer f hd).right i) (3*d*q) := by
  obtain ⟨x,_,rfl⟩ := (bijection f hq hd A).mp a
  exact layer f hd x

theorem separated_high (f : Statement q (Fin r)) (hq : 1≤q) (hd : 1≤d)
    {A B : Board (offer f hd).n} (a : high f hd A) (b : high f hd B) (ne : A≠B) :
    ∃ k, 6*d≤k ∧ Number (fun i => A i≠B i) k := by
  obtain ⟨x,_,rfl⟩ := (bijection f hq hd A).mp a
  obtain ⟨y,_,rfl⟩ := (bijection f hq hd B).mp b
  have pos : 1≤distance x y := by
    have p : distance x y≠0 := fun z => ne (congrArg (encoded f hd) (ham_zero.mp z))
    omega
  exact ⟨_,Nat.le_mul_of_pos_right _ pos,scale f hd x y⟩

#print axioms one
#print axioms bijection
#print axioms tally
#print axioms scale
#print axioms central_high
#print axioms separated_high

end Grid.Duo.Middle
