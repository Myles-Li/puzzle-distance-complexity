-- SPDX-License-Identifier: MIT
import TinyMotion
/-!
下降方向串，包括空串。每个串以其首方向唯一归入一个分支。
合并相同盘面时须保留各分支的路径重数。这里只给数学定义，
最终计数证书用逐盘的有限递推核查，不直接规约这棵树。
-/
open ClearRows Parking OptimalSearch Belt.Reversed
namespace Geo.Tiny
set_option maxHeartbeats 1200000

abbrev Words := List (List Dir)

open Classical in
noncomputable def children (f : Normal 5 → Words) (x : Normal 5) (d : Dir) : Words :=
  if Good x d then (f (shift x d)).map (List.cons d) else []

noncomputable def words : Nat → Normal 5 → Words
  | 0,_ => [[]]
  | k+1,x =>
    let b := children (words k) x
    [] :: (b .up ++ (b .dn ++ (b .lt ++ b .rt)))

theorem in_append {A : Type} {x : A} {l r : List A} : x∈l++r ↔ x∈l ∨ x∈r := by
  induction l with
  | nil => simp
  | cons y ys ih => simp [ih,or_assoc]

theorem disjoint_append {A : Type} {l r : List A} (hl : Distinct l) (hr : Distinct r)
    (apart : ∀ x, x∈l → x∉r) : Distinct (l++r) := by
  induction l with
  | nil => exact hr
  | cons i l ih =>
    exact ⟨fun h => (in_append.mp h).elim hl.1 (apart _ (by simp)),
      ih hl.2 (fun _ h => apart _ (by simp [h]))⟩

variable {x y : Normal 5} {w : List Dir} {d : Dir} {g : Nat}
    {f : Normal 5 → Words}

theorem branch_empty : []∉children f x d := by
  unfold children
  split <;> simp

theorem branch_head : d::w∈children f x d ↔ Good x d ∧ w∈f (shift x d) := by
  unfold children
  split <;> simp_all

theorem branch_iff {e : Dir} :
    e::w∈children f x d ↔ e=d ∧ Good x d ∧ w∈f (shift x d) := by
  by_cases h : e=d
  · subst e; simp [branch_head]
  unfold children
  split <;> simp [h,Ne.symm h]

theorem branch_apart {e : Dir} (ne : d≠e)
    (m : w∈children f x d) : w∉children f x e := by
  cases w with
  | nil => exact False.elim (branch_empty m)
  | cons t u =>
    exact fun m' => ne ((branch_iff.mp m).1.symm.trans (branch_iff.mp m').1)

theorem words_distinct (g : Nat) (x : Normal 5) : Distinct (words g x) := by
  induction g generalizing x with
  | zero => exact ⟨by simp,trivial⟩
  | succ g ih =>
    have block (d : Dir) : Distinct (children (words g) x d) := by
      unfold children
      split
      · exact distinct_image (fun _ _ e => (List.cons.inj e).2) (ih _)
      exact trivial
    rw [words]
    refine ⟨?_,disjoint_append (block _) (disjoint_append (block _)
      (disjoint_append (block _) (block _) ?_) ?_) ?_⟩
    · simp only [in_append,branch_empty,or_self,not_false_eq_true]
    · exact fun _ h => branch_apart (by decide) h
    · intro w h z
      exact (in_append.mp z).elim (branch_apart (by decide) h) (branch_apart (by decide) h)
    · intro w h z
      rcases in_append.mp z with a|a
      · exact branch_apart (by decide) h a
      exact (in_append.mp a).elim (branch_apart (by decide) h) (branch_apart (by decide) h)

theorem head_word (k : Nat) :
    d::w ∈ words (k+1) x ↔ Good x d ∧ w∈words k (shift x d) := by
  cases d <;> simp [words,in_append,branch_iff]

theorem path_head : (∃ y, Path x (d::w) y) ↔
    Good x d ∧ ∃ y, Path (shift x d) w y := by
  constructor
  · rintro ⟨y,p⟩
    cases p with
    | head h tail => exact ⟨h,y,tail⟩
  rintro ⟨h,y,p⟩
  exact ⟨y,.head h p⟩

theorem word_iff (g : Nat) (full : score 5 x≤g) : w∈words g x ↔ ∃ y, Path x w y := by
  induction g generalizing x w with
  | zero =>
    cases w with
    | nil => exact iff_of_true (by simp [words]) ⟨_,.stay⟩
    | cons d w =>
      have bad : ¬Good x d := by intro h; have := h.2; omega
      rw [path_head]
      simp [words,bad]
  | succ g ih =>
    cases w with
    | nil => exact iff_of_true (by simp [words]) ⟨_,.stay⟩
    | cons d w =>
      rw [path_head,head_word]
      by_cases h : Good x d
      · have := h.2
        rw [ih (by omega)]
      simp [h]


abbrev Domain := Normal 5 → Nat → Prop

def Child (R : Domain) (x : Normal 5) (d : Dir) (k : Nat) :=
  (¬Good x d ∧ k=0) ∨ (Good x d ∧ R (shift x d) k)

def Rule (R : Domain) (x : Normal 5) (k : Nat) :=
  ∃ a b c e, k=1+a+b+c+e ∧ Child R x .up a ∧ Child R x .dn b ∧
    Child R x .lt c ∧ Child R x .rt e

def Closed (R : Domain) := ∀ x k, R x k → Rule R x k

variable {R : Domain} {k : Nat}

theorem Child.length (h : Child R x d k) (price : score 5 x≤g+1)
    (count : ∀ y j, R y j → score 5 y≤g → (words g y).length=j) :
    (children (words g) x d).length=k := by
  unfold children
  rcases h with ⟨bad,rfl⟩ | ⟨good,m⟩
  · rw [if_neg bad]; rfl
  rw [if_pos good,List.length_map]
  have := good.2
  exact count _ _ m (by omega)

theorem Closed.count (cl : Closed R) (g : Nat) :
    ∀ y j, R y j → score 5 y≤g → (words g y).length=j := by
  induction g with
  | zero =>
    intro x k m free
    have no (d : Dir) (p : Nat) (branch : Child R x d p) : p=0 := by
      rcases branch with ⟨_,e⟩ | ⟨good,_⟩
      · exact e
      have := good.2
      omega
    obtain ⟨a,b,c,e,eq,h₁,h₂,h₃,h₄⟩ := cl _ _ m
    rw [eq,no _ _ h₁,no _ _ h₂,no _ _ h₃,no _ _ h₄]
    rfl
  | succ g ih =>
    intro x k m price
    obtain ⟨a,b,c,e,eq,h₁,h₂,h₃,h₄⟩ := cl _ _ m
    rw [words,List.length_cons,List.length_append,List.length_append,List.length_append,
      h₁.length price ih,h₂.length price ih,h₃.length price ih,h₄.length price ih]
    omega

theorem Child.progress (h : Child R x d k) (gd : Good x d) :
    ∃ j, R (shift x d) j :=
  ⟨k, (h.resolve_left fun h' => h'.1 gd).2⟩

theorem Closed.step (cl : Closed R) (m : R x k) (gd : Good x d) :
    ∃ j, R (shift x d) j := by
  obtain ⟨_,_,_,_,_,a,b,c,e⟩ := cl _ _ m
  cases d
  · exact a.progress gd
  · exact b.progress gd
  · exact c.progress gd
  · exact e.progress gd

theorem Closed.all (cl : Closed R) (m : R x k) (p : Path x w y) :
    ∃ j, R y j := by
  induction p generalizing k with
  | stay => exact ⟨_,m⟩
  | head good _ ih =>
    obtain ⟨j,u⟩ := cl.step m good
    exact ih u

end Geo.Tiny
