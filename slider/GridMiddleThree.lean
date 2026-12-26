-- SPDX-License-Identifier: MIT
import GridMiddleCorners

/-!
距离为三的基本情形。若起点有一个朝向终点的较贵邻居，
另取便宜邻居并做两种翻转，所得顶点与较贵邻居相邻，因此便宜。
若没有这样的较贵邻居，先从终点走一步，再任选中间的编辑。
-/
namespace Grid.Duo.Middle
open Physical PuzzleLogic SwitchCost
variable {q r d : Nat} {u v : Code q d}

theorem bridge (f : Statement q (Fin r)) (hd : 1≤d) (h : distance u v=3) :
    ∃ x y, distance u x=1 ∧ distance x y=1 ∧ distance y v=1 ∧
      ¬Failed f hd x ∧ ¬Failed f hd y := by
  by_cases bad : ∃ i, u i≠v i ∧ Failed f hd (flipBit i u)
  · obtain ⟨i,e,paid⟩ := bad
    obtain ⟨j,g,ok⟩ := forward f hd (Nat.le_of_eq h.symm)
    have ne : i≠j := by intro c; subst j; exact ok paid
    have n : flipBit j u i≠v i := by rw [flipBit,if_neg ne]; exact e
    have a := closer j g
    have b := closer i n
    refine ⟨_,_,flip_cost j u,flip_cost i _,by omega,ok,?_⟩
    rw [flip_swap]
    exact independent f hd paid (flip_cost _ _)
  have e : distance v u=3 := (Valley.commute v u).trans h
  obtain ⟨i,diff,ok⟩ := forward f hd (Nat.le_of_eq e.symm)
  have a := closer i diff
  rw [Valley.commute _ u,e] at a
  have ne : u≠flipBit i v := fun eq => by rw [eq,ham_refl] at a; omega
  obtain ⟨j,g⟩ := differing ne
  have ji : j≠i := by intro c; subst j; exact g (change i diff).symm
  have b := closer j g
  have diff' : u j≠v j := by rw [flipBit,if_neg ji] at g; exact g
  exact ⟨_,_,flip_cost j u,show distance (flipBit j u) (flipBit i v)=1 by omega,
    (Valley.commute _ _).trans (flip_cost i v),fun paid => bad ⟨j,diff',paid⟩,ok⟩

abbrev CheapEdits (f : Statement q (Fin r)) (hd : 1≤d) (u v : Code q d) (k : Nat) :=
  Edits (offer f hd) (offer f hd).K (plate f hd u) (plate f hd v) k

theorem begin_at (f : Statement q (Fin r)) (hq : 1≤q) (hd : 1≤d)
    (a : ¬Failed f hd u) : CheapEdits f hd u u 0 :=
  .start ((output f hd).2.2.ok u) ((price f hq hd _).1.mpr a).1

theorem continue_to (f : Statement q (Fin r)) (hq : 1≤q) (hd : 1≤d)
    {x : Code q d} {k : Nat} (p : CheapEdits f hd u v k)
    (edge : distance v x=1) (cheap : ¬Failed f hd x) : CheapEdits f hd u x (k+1) :=
  .next p ((adjacent f hd _ _).mpr edge) ((output f hd).2.2.ok x)
    ((price f hq hd _).1.mpr cheap).1

theorem three_path (f : Statement q (Fin r)) (hq : 1≤q) (hd : 1≤d)
    (a : ¬Failed f hd u) (b : ¬Failed f hd v) (eq : distance u v=3) :
    CheapEdits f hd u v 3 := by
  obtain ⟨x,y,e,g,h,first,second⟩ := bridge f hd eq
  have p := continue_to f hq hd (begin_at f hq hd a) e first
  have q := continue_to f hq hd p g second
  exact continue_to f hq hd q h b

theorem long_path (f : Statement q (Fin r)) (hq : 1≤q) (hd : 1≤d)
    (a : ¬Failed f hd u) (b : ¬Failed f hd v) (long : 3≤distance u v) :
    CheapEdits f hd u v (distance u v) := by
  generalize eq : distance u v=k at long ⊢
  induction k generalizing v with
  | zero => omega
  | succ k ih =>
    by_cases three : k+1=3
    · rw [three]
      exact three_path f hq hd a b (eq.trans three)
    have vu := (Valley.commute v u).trans eq
    obtain ⟨i,diff,cheap⟩ := forward f hd (show 3≤distance v u by omega)
    have first := closer i diff
    have recEq : distance u (flipBit i v)=k := by rw [Valley.commute]; omega
    exact continue_to f hq hd (ih cheap recEq (by omega)) ((Valley.commute _ _).trans (flip_cost i v)) b

#print axioms bridge
#print axioms three_path
#print axioms long_path

end Grid.Duo.Middle
