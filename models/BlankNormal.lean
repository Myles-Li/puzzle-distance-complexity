-- SPDX-License-Identifier: MIT
-- 真实空格归角与全盘费用。md 严格排除空格，不将空格距离并入主项。
import models.CoreOrder
namespace Freight
open SlideCore SharedLine SharedGrid

variable {n m k : Nat} {A B : Board} {a b : Cell}

def md (n : Nat) (A : Board) (a : Cell) :=
  Whole n (fun p => if p=a then 0 else dist p (A p))

theorem mass_below (h : IsBoard n A) (ha : inside n a) : mass n A ≤ md n A a + 2*n := by
  have b := dist_cap ha (h.valid _ ha)
  have s := total_mono (n*n)
    (f:=fun i => dist (square n i) (A (square n i)))
    (g:=fun i => (if square n i=a then 0 else dist (square n i) (A (square n i))) +
      (if square n i=a then 2*n else 0)) (by
        intro i _
        by_cases e : square n i=a
        · simpa [e] using b
        simp [e])
  rw [total_add] at s
  exact Nat.le_trans s (Nat.add_le_add_left (pick_one (square_sep n) a (2*n)) _)

theorem mass_step (A : Board) (ha : inside n a) (hb : inside n b) (e : dist a b=1) :
    mass n (swap a b A) ≤ mass n A + 2 := by
  let f := fun i => exchange a b (square n i)
  have d : Sep (n*n) f := by
    intro i j hi hj hit
    have h := congrArg (exchange a b) hit
    simp only [f,exchange_twice] at h
    exact square_sep _ _ _ hi hj h
  have valid (i) (hi : i<n*n) : inside n (f i) := exchange_ok ha hb (square_inside hi)
  have m := below_whole d valid (fun p => dist p (A p))
  have s := total_mono (n*n) (f:=fun i => dist (square n i) (swap a b A (square n i)))
    (g:=fun i => dist (f i) (A (f i)) + (if square n i=a then 1 else 0)
      + (if square n i=b then 1 else 0)) (by
        intro i _
        change dist (square n i) (A (f i)) ≤ _
        have h := tri (square n i) (f i) (A (f i))
        have t : dist (square n i) (f i) ≤ (if square n i=a then 1 else 0)
            + (if square n i=b then 1 else 0) := by
          dsimp only [f,exchange]
          split
          · rename_i eq; rw [eq,e]; omega
          split
          · rename_i eq; rw [eq,dist_symm,e]; omega
          simp [dist]
        dsimp only
        omega)
  rw [total_add,total_add] at s
  have u := pick_one (square_sep n) a 1
  have v := pick_one (square_sep n) b 1
  unfold mass Whole
  unfold Whole at m
  dsimp only at m ⊢
  omega

theorem mass_run (r : Run n A B a b m) : mass n B ≤ mass n A + 2*m := by
  induction r with
  | stop => omega
  | @step X _ _ _ _ _ ha hb adj _ ih =>
    have h := mass_step X ha hb adj
    omega

theorem closer (ha : inside n a) (hb : inside n b) (ne : a ≠ b) :
    ∃ c, inside n c ∧ dist a c=1 ∧ dist c b+1=dist a b := by
  have h : a.1≠b.1 ∨ a.2≠b.2 := by
    by_cases e : a.1=b.1
    · exact Or.inr (fun t => ne (Prod.ext e t))
    exact Or.inl e
  unfold inside at ha hb
  rcases h with e|e
  · by_cases d : a.1<b.1
    · exact ⟨(a.1+1,a.2),by simp [inside,dist]; omega⟩
    exact ⟨(a.1-1,a.2),by simp [inside,dist]; omega⟩
  by_cases d : a.2<b.2
  · exact ⟨(a.1,a.2+1),by simp [inside,dist]; omega⟩
  exact ⟨(a.1,a.2-1),by simp [inside,dist]; omega⟩

theorem walk_to (ha : inside n a) (hb : inside n b) (d : dist a b ≤ m) (A : Board) :
    ∃ B, Run n A B a b m := by
  induction m generalizing a A with
  | zero =>
    have same : a=b := by unfold dist at d; exact Prod.ext (by omega) (by omega)
    subst a; exact ⟨_,.stop hb⟩
  | succ m ih =>
    by_cases e : a=b
    · subst a; exact ⟨_,.stop hb⟩
    obtain ⟨c,hc,h,t⟩ := closer ha hb e
    obtain ⟨B,r⟩ := ih hc (by omega) (swap a c A)
    exact ⟨B,.step ha hc h r⟩

theorem normal (h : IsBoard n A) (ha : inside n a) (hb : inside n b) :
    ∃ B, Run n A B a b (2*n) ∧ mass n B ≤ md n A a + 6*n := by
  obtain ⟨B,r⟩ := walk_to ha hb (dist_cap ha hb) A
  have u := mass_below h ha
  have v := mass_run r
  exact ⟨B,r,by omega⟩

#print axioms normal
end Freight



