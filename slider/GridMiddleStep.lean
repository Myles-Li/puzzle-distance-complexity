-- SPDX-License-Identifier: MIT
import GridMiddle

/-!
若 d≥2，删掉所有较贵盘仍可沿最短的三格编辑路径连接任意两个便宜盘。
当距离至少为二时，总有两种朝目标靠近的编辑，其中至多一种付费。
-/
namespace Grid.Duo.Middle
open Physical PuzzleLogic SwitchCost
variable {m q r d : Nat} {a b : Bits m}

theorem differing (e : a≠b) : ∃ i, a i≠b i := by
  apply Classical.byContradiction
  intro no
  exact e (funext fun i => Classical.byContradiction fun t => no ⟨i,t⟩)

theorem change (i : Fin m) (e : a i≠b i) : flipBit i a i=b i := by
  rw [flipBit,if_pos rfl]
  cases s : a i <;> cases t : b i <;> simp_all

theorem closer (i : Fin m) (e : a i≠b i) :
    distance (flipBit i a) b+1=distance a b := by
  rw [←flip_cost i a]
  unfold distance SwitchCost.count
  rw [←total_add]
  apply congrArg (total m)
  funext j
  by_cases eq : j=i
  · subst j
    simp only [miss,change i e]
    cases a i <;> cases b i <;> rfl
  simp [miss,flipBit,eq]

theorem two_edits (long : 2≤distance a b) :
    ∃ i j, a i≠b i ∧ a j≠b j ∧ flipBit i a≠flipBit j a := by
  have ne : a≠b := fun e => by rw [e,ham_refl] at long; omega
  obtain ⟨i,h⟩ := differing ne
  have first := closer i h
  have ne' : flipBit i a≠b := fun e => by rw [e,ham_refl] at first; omega
  obtain ⟨j,g⟩ := differing ne'
  have ji : j≠i := by intro e; subst j; exact g (change i h)
  have same : flipBit i a j=a j := if_neg ji
  have z : a j≠b j := fun e => g (same.trans e)
  refine ⟨i,j,h,z,?_⟩
  intro eq
  exact z (same.symm.trans ((congrFun eq j).trans (change j z)))

theorem avoid (f : Statement q (Fin r)) (hd : 1≤d) (far : 2≤d)
    {u v : Code q d} (long : 2≤distance u v) :
    ∃ t, distance u t=1 ∧ distance t v+1=distance u v ∧ ¬Failed f hd t := by
  obtain ⟨i,j,e,g,ne⟩ := two_edits long
  by_cases paid : Failed f hd (flipBit i u)
  · refine ⟨_,flip_cost j u,closer j g,?_⟩
    intro paid'
    have lo := apart hd paid.1 paid'.1 ne
    have hi := Valley.triangle (flipBit i u) u (flipBit j u)
    rw [Valley.commute (flipBit i u) u,flip_cost,flip_cost] at hi
    omega
  exact ⟨_,flip_cost i u,closer i e,paid⟩

theorem approach (f : Statement q (Fin r)) (hd : 1≤d) (far : 2≤d)
    {u v : Code q d} (ne : u≠v) (target : ¬Failed f hd v) :
    ∃ t, distance u t=1 ∧ distance t v+1=distance u v ∧ ¬Failed f hd t := by
  by_cases big : 2≤distance u v
  · exact avoid f hd far big
  have pos : distance u v≠0 := fun z => ne (ham_zero.mp z)
  exact ⟨v,by omega,by rw [ham_refl]; omega,target⟩

#print axioms closer
#print axioms two_edits
#print axioms avoid
#print axioms approach

end Grid.Duo.Middle
