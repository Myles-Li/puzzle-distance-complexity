-- SPDX-License-Identifier: MIT
-- 从实际双射计数重边，构造行、列、行三层排序。非构造选择只用于证明存在。
import RectHall
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

namespace Rect
open P
abbrev Grid (m n : Nat) := Fin m × Fin n
abbrev Board (m n : Nat) := P (Grid m n)
variable {m n : Nat}

def mass (f : Grid m n → Nat) : Nat := total m (fun i => total n (fun j => f (i,j)))
theorem mass_ext (f g : Grid m n → Nat) (h : ∀ z, f z=g z) : mass f=mass g :=
  congrArg mass (funext h)
theorem mass_flip (f : Grid m n → Grid m n → Nat) :
    mass (fun p => mass (f p))=mass (fun q => mass (fun p => f p q)) := by
  unfold mass
  calc
    _ = total m (fun i => total m (fun a =>
          total n (fun j => total n (fun b => f (i,j) (a,b))))) := by
          apply total_ext; intro i
          exact total_swap (fun j a => total n (fun b => f (i,j) (a,b)))
    _ = total m (fun a => total m (fun i =>
          total n (fun j => total n (fun b => f (i,j) (a,b))))) := by
          exact total_swap (fun i a => total n (fun j => total n (fun b => f (i,j) (a,b))))
    _ = total m (fun a => total m (fun i =>
          total n (fun b => total n (fun j => f (i,j) (a,b))))) := by
          apply total_ext; intro a; apply total_ext; intro i
          exact total_swap (fun j b => f (i,j) (a,b))
    _ = _ := by
          apply total_ext; intro a
          exact total_swap (fun i b => total n (fun j => f (i,j) (a,b)))

theorem mass_pick (z : Grid m n) (f : Grid m n → Nat) :
    mass (fun x => if x=z then f x else 0)=f z := by
  obtain ⟨a,b⟩ := z
  unfold mass
  have eq (i : Fin m) : total n (fun j => if (i,j)=(a,b) then f (i,j) else 0)=
      if i=a then f (i,b) else 0 := by
    by_cases e : i=a
    · subst i
      simpa using total_pick b (fun j => f (a,j))
    simp [e]
  simp only [eq]
  exact total_pick a (fun i => f (i,b))

theorem mass_reindex (p : Board m n) (f : Grid m n → Nat) :
    mass (fun x => f (p x))=mass f := by
  let F (x y : Grid m n) := if y=p x then f y else 0
  have row (x : Grid m n) : mass (F x)=f (p x) := mass_pick _ _
  have col (y : Grid m n) : mass (fun x => F x y)=f y := by
    have eq (x : Grid m n) : y=p x ↔ x=p.rev y :=
      ⟨fun e => by rw [e]; simp,fun e => by rw [e]; simp⟩
    simp only [F,eq]
    exact mass_pick (p.rev y) (fun _ => f y)
  have h := mass_flip F
  simp only [row,col] at h
  exact h

def rows (A : Fin m → P (Fin n)) : Board m n :=
  ⟨fun x => (x.1,A x.1 x.2), fun x => (x.1,(A x.1).rev x.2),
   by intro x; simp, by intro x; simp⟩
def cols (A : Fin n → P (Fin m)) : Board m n :=
  ⟨fun x => (A x.2 x.1,x.2), fun x => ((A x.2).rev x.1,x.2),
   by intro x; simp, by intro x; simp⟩
@[simp] theorem rows_apply (A : Fin m → P (Fin n)) (x : Grid m n) :
    rows A x=(x.1,A x.1 x.2) := rfl
@[simp] theorem cols_apply (A : Fin n → P (Fin m)) (x : Grid m n) :
    cols A x=(A x.2 x.1,x.2) := rfl
theorem rows_mul (A B : Fin m → P (Fin n)) :
    rows A * rows B = rows (fun i => A i * B i) := rfl
@[simp] theorem rows_one : rows (fun _ : Fin m => (1:P (Fin n)))=1 := rfl

def traffic (p : Board m n) (i a : Fin m) :=
  total n (fun j => if (p (i,j)).1=a then 1 else 0)
theorem traffic_row (p : Board m n) (i : Fin m) :
    total m (traffic p i)=n := by
  have eq (j : Fin n) : total m (fun a => if (p (i,j)).1=a then 1 else 0)=1 := by
    have e (a : Fin m) : (p (i,j)).1=a ↔ a=(p (i,j)).1 := eq_comm
    simp only [e,single]
  have h := total_swap (fun (a : Fin m) (j : Fin n) => if (p (i,j)).1=a then 1 else 0)
  simp only [eq,total_const,Nat.mul_one] at h
  exact h
theorem traffic_col (p : Board m n) (a : Fin m) :
    total m (fun i => traffic p i a)=n := by
  change mass (fun x => if (p x).1=a then 1 else 0)=n
  rw [mass_reindex p (fun x => if x.1=a then 1 else 0)]
  unfold mass
  have eq (i : Fin m) : total n (fun _ => if i=a then 1 else 0)=if i=a then n else 0 := by
    by_cases e : i=a <;> simp [e]
  simp only [eq,single]

-- 若残余映射逐行不动，则逆映射也逐行不动，可逐行抽出真实双射。
theorem row_only (p : Board m n) (h : ∀ x, (p x).1=x.1) :
    ∃ A : Fin m → P (Fin n), p=rows A := by
  have h' (x : Grid m n) : (p.rev x).1=x.1 := by
    simpa only [apply_rev] using (h (p.rev x)).symm
  let A (i : Fin m) : P (Fin n) := ⟨fun j => (p (i,j)).2, fun j => (p.rev (i,j)).2,
    by
      intro j
      have e : (i,(p.rev (i,j)).2)=p.rev (i,j) := Prod.ext (h' (i,j)).symm rfl
      dsimp only
      rw [e,apply_rev],
    by
      intro j
      have e : (i,(p (i,j)).2)=p (i,j) := Prod.ext (h (i,j)).symm rfl
      dsimp only
      rw [e,rev_apply]⟩
  exact ⟨A,P.ext (fun x => Prod.ext (h x) rfl)⟩

theorem layer (p : Board m n) :
    ∃ (A C : Fin m → P (Fin n)) (B : Fin n → P (Fin m)),
      p=rows C * (cols B * rows A) := by
  obtain ⟨B,hB⟩ := color n (traffic p) (traffic_row p) (traffic_col p)
  have hh (i : Fin m) : ∃ a : P (Fin n), ∀ j, (p (i,j)).1=B (a j) i :=
    hist (fun j => (p (i,j)).1) (fun k => B k i) (fun t => (hB i t).symm)
  let A i := Classical.choose (hh i)
  have hA (i : Fin m) (j : Fin n) : (p (i,j)).1=B (A i j) i := Classical.choose_spec (hh i) j
  let q := cols B * rows A
  have hq (x : Grid m n) : (p x).1=(q x).1 := hA x.1 x.2
  have hc (x : Grid m n) : ((p*q.rev) x).1=x.1 := by
    rw [mul_apply,hq,apply_rev]
  obtain ⟨C,hC⟩ := row_only _ hc
  refine ⟨A,C,B,?_⟩
  rw [← hC]
  change p=p*q.rev*q
  rw [assoc,rev_cancel,mul_one]

end Rect
#print axioms Rect.mass_reindex
#print axioms Rect.layer
