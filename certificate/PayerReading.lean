-- SPDX-License-Identifier: MIT
-- 按真实步的移动轴核算同一条路径上两种读序的逆序变化。
import PayerTriangle
open Parking OptimalSearch OptimalSearch.Sliding Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Axis
variable {n a b : Nat} {x y u : Normal n}
  {v w : List (Full (Number n))} {α : Number n}

def turns (d : Bool) (a : Full (Number n)) := if a.2=d then 1 else 0

theorem count_cost (d : Bool) (v : List (Full (Number n))) :
    cost (turns d) v=axisCount d v := by
  induction v with
  | nil => rfl
  | cons e v ih => rw [cost_cons,axisCount,ih];rfl

theorem axis_same (h : ∀ j,count j v=count j w) (d : Bool) :
    axisCount d v=axisCount d w := by
  rw [←count_cost,←count_cost,cost_eq h]

abbrev code (n : Nat) (d rev : Bool) (x : Normal n) := keys n d rev x

def Bounds (n : Nat) (u x : Normal n) (w : List (Full (Number n))) :=
  ∀ d rev g, inv (code n d rev u) g (labels n) ≤
    inv (code n d rev x) g (labels n)+(n-1)*axisCount d w

theorem path_counts (p : Walk (RealEdge n) u a x) :
    ∃ w, w.length=a ∧ Common project (rule n) u x w ∧ Bounds n u x w := by
  induction p with
  | root =>
    exact ⟨[],rfl,fun _ => .root,fun _ _ _ => by simp [axisCount]⟩
  | @snoc k x y _ e ih =>
    obtain ⟨w,len,acts,bound⟩ := ih
    obtain ⟨a,proj⟩ := simulate n x y e
    refine ⟨w++[a],by simp [len],?_,?_⟩
    · intro P
      rw [List.map_append]
      exact .snoc (acts P) (proj P)
    intro d rev g
    obtain ⟨i,hit⟩ := e.2.2.2.2
    have step := one_read d rev g (clean_labels n) e hit
    rw [if_pos (complete_labels _ _)] at step
    have eq : a.2=vertical x.2 y.2 := (proj []).2.2.2.2.1
    have le := bound d rev g
    unfold code at le ⊢
    rw [axis_append,axisCount,axisCount,eq]
    unfold Sliding.width at step
    split <;> first | simp_all only [↓reduceIte,Nat.add_zero,Nat.mul_succ] <;> omega

theorem receipt (home : u.1 α=(rowGoal n).1 α) (away : (y.1 α).1≠((rowGoal n).1 α).1)
    (p : Walk (RealEdge n) u a y) (q : Walk (RealEdge n) y b (rowGoal n))
    (bill : a+b=score n u+2) :
    ∃ v w, Bounds n u y v ∧ Bounds n y (rowGoal n) w ∧
      ∀ d,axisCount d v + axisCount d w =
        axisCount d (wallet n u (rowGoal n)) + (if d then 2 else 0) := by
  obtain ⟨v,lv,cp,hp⟩ := path_counts p
  obtain ⟨w,lw,cq,hq⟩ := path_counts q
  have len : (v++w).length=score n u+2 := by rw [List.length_append,lv,lw,bill]
  have due := one_axis home true (vertical_extra home away cp cq) (combine cp cq) len
  refine ⟨v,w,hp,hq,?_⟩
  intro d
  have ed := axis_same due d
  rw [axis_append,axisCount,axisCount] at ed
  cases d <;> simp at ed ⊢ <;> omega

def Reversal (n : Nat) (u y : Normal n) (rev : Bool) :=
  ∃ A B, Switch (code n true rev u) (code n true rev y) (code n true rev (rowGoal n)) A B ∧
    n-1≤((labels n).filter A).length*((labels n).filter B).length

def Verified (n : Nat) (u : Normal n) :=
  ∃ (y : Normal n) (α : Number n) (a b : Nat), Filled n y ∧ u.1 α=(rowGoal n).1 α ∧
    (y.1 α).1≠((rowGoal n).1 α).1 ∧ Walk (RealEdge n) u a y ∧
    Walk (RealEdge n) y b (rowGoal n) ∧ a+b=score n u+2 ∧ ∀ rev,Reversal n u y rev

theorem scan_bound (fy : Filled n y) (hp : Bounds n u y v)
    (hq : Bounds n y (rowGoal n) w) (d rev : Bool)
    (cnt : axisCount d v + axisCount d w =
        axisCount d (wallet n u (rowGoal n)) + (if d then 2 else 0))
    (order : Reversal n u y rev) :
    inv (code n d rev u) (code n d rev (rowGoal n)) (labels n) ≤
      (n-1)*axisCount d (wallet n u (rowGoal n)) := by
  have sum := congrArg (fun j => (n-1)*j) cnt
  dsimp only at sum
  rw [Nat.mul_add,Nat.mul_add] at sum
  have last := hq d rev (code n d rev (rowGoal n))
  rw [inv_zero] at last
  cases d with
  | false =>
    have first := hp false rev (code n false rev (rowGoal n))
    simp only [Bool.false_eq_true,↓reduceIte,Nat.mul_zero] at sum
    omega
  | true =>
    obtain ⟨A,B,s,k⟩ := order
    have inj : ∀ i j,code n true rev y i=code n true rev y j → i=j :=
      fun i j e => fy.1.unique i j
        (rank_injective true rev (fy.1.labeled i) (fy.1.labeled j) e)
    have both := switch_triangle (g:=code n true rev y) inj s (labels n)
    have first := hp true rev (code n true rev y)
    rw [inv_zero] at first
    rw [Nat.mul_assoc] at both
    simp only [↓reduceIte] at sum
    omega

theorem Verified.inversions_ok (h : Verified n u) :
    AxisOK (inversions n (labels n) (rowGoal n)) (n-1) u (wallet n u (rowGoal n)) := by
  obtain ⟨y, α, a, b, fy, home, away, p, q, bill, ord⟩ := h
  obtain ⟨v,w,hp,hq,cnt⟩ := receipt home away p q bill
  intro d
  exact Nat.max_le.mpr ⟨scan_bound fy hp hq d false (cnt d) (ord false),
                        scan_bound fy hp hq d true (cnt d) (ord true)⟩

#print axioms path_counts
#print axioms receipt
#print axioms Verified.inversions_ok

-- MARKER
end Geo.Axis
