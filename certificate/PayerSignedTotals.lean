-- SPDX-License-Identifier: MIT
-- 同类正、负步数的差由端点决定。任意反对称价差沿路径的总和也只依赖端点。
import PayerBoundary
open Parking OptimalSearch OptimalSearch.Sliding Belt.Reversed
namespace Geo.Drift
open Wind Axis
variable {A B : Type}

theorem plus (f g : A → Int) (l : List A) :
    tot (fun a => f a + g a) l = tot f l + tot g l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [tot,tot,tot,ih]; omega

theorem minus (f g : A → Int) (l : List A) :
    tot (fun a => f a - g a) l = tot f l - tot g l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [tot,tot,tot,ih]; omega

theorem flat (f : A → Int) (l : List A) (no : ∀ a,a∈l → f a=0) : tot f l=0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [tot,no a (by simp),ih (fun b h => no b (by simp [h]))]
    rfl

theorem replace (f g : A → Int) (l : List A) (same : ∀ a,a∈l → f a=g a) :
    tot f l=tot g l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [tot,tot,same a (by simp),ih (fun b h => same b (by simp [h]))]

theorem mono (f g : A → Int) (l : List A) (le : ∀ a,a∈l → f a≤g a) :
    tot f l≤tot g l := by
  induction l with
  | nil => exact Int.le_refl _
  | cons a l ih =>
    have := le a (by simp)
    have := ih (fun b h => le b (by simp [h]))
    rw [tot,tot]
    omega

theorem mapped (f : A → B) (g : B → Int) (l : List A) :
    tot g (l.map f)=tot (fun a => g (f a)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons,tot,tot,ih]

theorem cast (f : A → Nat) (l : List A) :
    (total (l.map f) : Int)=tot (fun a => f a) l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons,total,tot,Int.ofNat_add,ih]

theorem swap (f : A → B → Int) (l : List A) (m : List B) :
    tot (fun a => tot (f a) m) l=tot (fun b => tot (fun a => f a b) l) m := by
  induction l with
  | nil => exact (flat _ m (fun _ _ => rfl)).symm
  | cons a l ih =>
    simp only [tot,ih]
    exact (plus _ _ m).symm

theorem together (a : A) (u v : List A) : a∈u++v ↔ a∈u ∨ a∈v := by
  induction u with
  | nil => simp
  | cons b u ih => simp [ih,or_assoc]

variable [DecidableEq A]

def Part (f : D A → Int) (q : A) (z : D A) := if z.1=q then f z else 0

theorem one (f : D A → Int) (opp : ∀ a,f (a,true)+f (a,false)=0) (q : A) (u : List (D A)) :
    tot (Part f q) u=f (q,true)*balance q u := by
  induction u with
  | nil => simp [tot,balance,count]
  | cons z u ih =>
    have p := opp q
    rw [tot,ih,show z::u=[z]++u from rfl,Wind.plus,Int.mul_add,single]
    obtain ⟨a,b⟩ := z
    by_cases eq : a=q
    · subst a
      cases b <;> simp [Part,sign,Int.mul_neg] <;> omega
    simp [Part,eq]

theorem skew (u v : List (D A)) (f : D A → Int)
    (opp : ∀ a,f (a,true)+f (a,false)=0) (same : ∀ q,balance q u=balance q v) :
    tot f u=tot f v := by
  have aux (s : List A) (g : D A → Int) (pair : ∀ a,g (a,true)+g (a,false)=0)
      (outside : ∀ z,z∈u ∨ z∈v → z.1∉s → g z=0) : tot g u=tot g v := by
    induction s generalizing g with
    | nil =>
      rw [flat g u (fun a h => outside a (.inl h) (by simp)),
          flat g v (fun a h => outside a (.inr h) (by simp))]
    | cons a s ih =>
      have pay := ih (fun z => g z-Part g a z) (by
        intro b
        have := pair b
        by_cases eq : b=a <;> simp [Part,eq] <;> omega) (by
          intro z hz fresh
          by_cases eq : z.1=a
          · simp [Part,eq]
          simp [Part,eq,outside z hz (by simp [eq,fresh])])
      rw [minus,minus,one g pair,one g pair,same] at pay
      have he := congrArg (fun z => z + g (a,true) * balance a v) pay
      dsimp only at he
      rw [Int.sub_add_cancel,Int.sub_add_cancel] at he
      exact he
  refine aux (u.map Prod.fst++v.map Prod.fst) f opp ?_
  intro z hz no
  cases hz with
  | inl h => exact False.elim (no (by rw [together]; first | exact .inl (List.mem_map.mpr ⟨_,h,rfl⟩) | exact .inr (List.mem_map.mpr ⟨_,h,rfl⟩)))
  | inr h => exact False.elim (no (by rw [together]; first | exact .inl (List.mem_map.mpr ⟨_,h,rfl⟩) | exact .inr (List.mem_map.mpr ⟨_,h,rfl⟩)))

#print axioms swap
#print axioms skew
end Geo.Drift
