-- SPDX-License-Identifier: MIT
import GridMiddleWrite

/-!
滑块中央层应用的总入口。输入 q 与 d 正，输出两张逐格表和共同阈值。
所有高费用补全恰由不能延拓的原字给出，并且相互远离。
-/
namespace Grid.Duo.Middle
open Physical PuzzleLogic SwitchCost
variable {q r d : Nat}

theorem worst (f : Statement q (Fin r)) (hq : 1≤q) (hd : 1≤d) :
    let o := offer f hd
    WorstLE o.rule o.fill o.K ↔ Yes f := by
  intro o
  constructor
  · intro bound x
    apply Classical.byContradiction
    intro bad
    have hard := (bijection f hq hd _).mpr ⟨x,bad,rfl⟩
    obtain ⟨qs,path,_⟩ := hard.2.1
    have impossible : o.K+2≤o.K := hard.2.threshold.mp (bound _ hard.1 ⟨qs,path⟩)
    omega
  intro answers A a _
  obtain ⟨w,rfl⟩ := (output f hd).2.2.onto A a
  have low : ¬Failed f hd w := fun z => z.2 (answers _)
  exact ((price f hq hd w).1.mpr low).1

theorem cheap_ends (f : Statement q (Fin r)) (hq : 1≤q) (hd : 1≤d) :
    let o := offer f hd
    Exact o.rule o.left o.K ∧ Exact o.rule o.right o.K := by
  have cheap (b : Bool) := (price f hq hd (fun _ => b)).1.mpr
    (fun h => (no_witness f hd _).mp h ⟨_,end_free f hq hd b⟩)
  dsimp only
  rw [(endpoints f hd).1,(endpoints f hd).2]
  exact ⟨cheap false,cheap true⟩

theorem board_count (f : Statement q (Fin r)) (hd : 1≤d) :
    let o := offer f hd
    Number o.fill (2^(2*d*q)) ∧ Number (fun i => o.left i≠o.right i) (6*d*q) := by
  have p := (output f hd).2.1.2.2.2.2
  have a := p.1
  have b := p.2.1
  rw [size_width] at a b
  rw [←Nat.mul_assoc,←Nat.mul_assoc] at b
  exact ⟨a,b⟩

theorem realization (f : Statement q (Fin r)) (hq : 1≤q) (hd : 1≤d) :
    let o := offer f hd
    let M := width q d
    M=2*d*q ∧ (formula f hd).size=f.size+4*M+10 ∧
    o.n≤degreeFive M r (f.size+4*M+10) ∧ o.Legal M ∧
    Single o ∧ (Exact o.rule o.left o.K ∧ Exact o.rule o.right o.K) ∧
    (WorstLE o.rule o.fill o.K ↔ Yes f) ∧
    (∀ k, Number (high f hd) k ↔ Number (NoAnswer f) k) ∧
    (∀ A, high f hd A ↔ ∃ x, NoAnswer f x ∧ encoded f hd x=A) ∧
    (∀ A, high f hd A → Number (fun i => A i≠o.left i) (3*d*q) ∧
      Number (fun i => A i≠o.right i) (3*d*q)) ∧
    (∀ A B, high f hd A → high f hd B → A≠B →
      ∃ k, 6*d≤k ∧ Number (fun i => A i≠B i) k) := by
  exact ⟨size_width q d,formula_size f hd,(output f hd).1,(output f hd).2.1,
    restricted f hq hd,cheap_ends f hq hd,worst f hq hd,tally f hq hd,bijection f hq hd,
    fun _ => central_high f hq hd,fun _ _ => separated_high f hq hd⟩

#print axioms worst
#print axioms cheap_ends
#print axioms board_count
#print axioms realization

end Grid.Duo.Middle
