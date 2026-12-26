-- SPDX-License-Identifier: MIT
-- 只使用 Lean 4.8.0 的 Init。有限置换、换位、自然数求和。
import Init
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

namespace Rect

structure P (A : Type) where
  f : A → A
  g : A → A
  fg : ∀ x, f (g x) = x
  gf : ∀ x, g (f x) = x

variable {A B : Type} {m n : Nat}

namespace P
instance : CoeFun (P A) (fun _ => A → A) := ⟨f⟩
def rev (p : P A) : P A := ⟨p.g,p.f,p.gf,p.fg⟩
instance : OfNat (P A) 1 := ⟨⟨id,id,fun _ => rfl,fun _ => rfl⟩⟩
instance : Mul (P A) := ⟨fun p q => ⟨p.f ∘ q.f,q.g ∘ p.g,
    fun x => by simp only [Function.comp_apply,q.fg,p.fg],
    fun x => by simp only [Function.comp_apply,p.gf,q.gf]⟩⟩

@[simp] theorem one_apply (x : A) : (1:P A) x=x := rfl
@[simp] theorem mul_apply (p q : P A) (x : A) : (p*q) x=p (q x) := rfl
@[simp] theorem rev_apply (p : P A) (x : A) : p.rev (p x)=x := p.gf x
@[simp] theorem apply_rev (p : P A) (x : A) : p (p.rev x)=x := p.fg x
@[simp] theorem rev_rev (p : P A) : p.rev.rev=p := rfl
@[simp] theorem rev_mul (p q : P A) : (p*q).rev=q.rev*p.rev := rfl
@[simp] theorem rev_one : (1:P A).rev=1 := rfl
@[simp] theorem one_mul (p : P A) : 1*p=p := rfl
@[simp] theorem mul_one (p : P A) : p*1=p := rfl
theorem assoc (p q r : P A) : p*q*r=p*(q*r) := rfl
theorem inj (p : P A) {x y : A} (e : p x=p y) : x=y := by
  simpa only [rev_apply] using congrArg p.rev.f e
@[simp] theorem inj_eq (p : P A) {x y : A} : p x=p y ↔ x=y :=
  ⟨p.inj,congrArg p.f⟩
theorem ext {p q : P A} (h : ∀ x, p x=q x) : p=q := by
  have e : p.f=q.f := funext h
  have d : p.g=q.g := by
    funext x
    exact p.inj ((p.fg x).trans ((h _).trans (q.fg x)).symm)
  cases p; cases q
  simp_all
@[simp] theorem rev_cancel (p : P A) : p.rev*p=1 := ext (by intro x; simp)
@[simp] theorem cancel_rev (p : P A) : p*p.rev=1 := ext (by intro x; simp)
@[simp] theorem rev_cancel_assoc (p q : P A) : p.rev*(p*q)=q := by rw [← assoc,rev_cancel,one_mul]
@[simp] theorem cancel_rev_assoc (p q : P A) : p*(p.rev*q)=q := by rw [← assoc,cancel_rev,one_mul]
theorem mul_cancel_left (p : P A) {a b : P A} (e : p*a=p*b) : a=b := by
  exact ext (fun x => p.inj (congrArg (fun r : P A => r x) e))

variable [DecidableEq A]
def exchange (a b x : A) := if x=a then b else if x=b then a else x
theorem exch_twice (a b x : A) : exchange a b (exchange a b x)=x := by
  by_cases h : x=a
  · subst x; by_cases e : b=a <;> simp [exchange,e]
  by_cases e : x=b
  · subst x; simp [exchange,h]
  simp [exchange,h,e]

def sw (a b : A) : P A := ⟨exchange a b, exchange a b,exch_twice a b,exch_twice a b⟩
theorem sw_def (a b x : A) : sw a b x=if x=a then b else if x=b then a else x := rfl
@[simp] theorem sw_left (a b : A) : sw a b a=b := by simp [sw_def]
@[simp] theorem sw_right (a b : A) : sw a b b=a := by
  by_cases e : b=a <;> simp [sw_def,e]
theorem sw_other {a b x : A} (ha : x≠a) (hb : x≠b) : sw a b x=x := by simp [sw_def,ha,hb]
@[simp] theorem sw_rev (a b : A) : (sw a b).rev=sw a b := rfl
@[simp] theorem sw_sq (a b : A) : sw a b*sw a b=1 := cancel_rev (sw a b)
@[simp] theorem sw_twice (a b x : A) : sw a b (sw a b x)=x := exch_twice a b x
@[simp] theorem sw_diag (a : A) : sw a a=1 := by
  apply ext; intro x; by_cases e : x=a <;> simp [e,sw_def]
theorem sw_symm (a b : A) : sw a b=sw b a := by
  apply ext; intro x
  by_cases e : x=a
  · subst x; simp
  by_cases d : x=b
  · subst x; simp
  simp [sw_other e d,sw_other d e]
theorem sw_comm (p : P A) (a b : A) : p*sw a b=sw (p a) (p b)*p := by
  apply ext; intro x; by_cases e : x=a <;> by_cases d : x=b <;> simp [sw_def,e,d]
theorem sw_pass (p : P A) (a b : A) : sw a b*p=p*sw (p.rev a) (p.rev b) := by
  rw [sw_comm]; simp
end P

-- 独立实现 Fin 上的有限求和，不引入外部有限集或群库。
def total : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n+1, f => total n (fun i => f i.castSucc) + f (Fin.last n)

theorem total_ext (f g : Fin n → Nat) (h : ∀ i, f i=g i) : total n f=total n g := by
  exact congrArg (total n) (funext h)

theorem total_le {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) : total n f ≤ total n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    simp only [total]
    exact Nat.add_le_add (ih (fun i => h i.castSucc)) (h _)

@[simp] theorem total_const (n t : Nat) : total n (fun _ => t)=n*t := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp [total,ih,Nat.succ_mul]

theorem total_add (f g : Fin n → Nat) :
    total n (fun i => f i + g i)=total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem total_mul (f : Fin n → Nat) (d : Nat) :
    total n (fun i => f i*d)=total n f*d := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total,Nat.add_mul]
    rw [ih (fun i => f i.castSucc)]

theorem total_swap (f : Fin m → Fin n → Nat) :
    total m (fun i => total n (f i))=total n (fun j => total m (fun i => f i j)) := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    simp only [total]
    rw [total_add (fun j => total m (fun i => f i.castSucc j)) (f (Fin.last m))]
    rw [ih (fun i => f i.castSucc)]

@[simp] theorem single (a : Fin n) (t : Nat) :
    total n (fun i => if i=a then t else 0)=t := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    rw [total]
    by_cases h : a.val=n
    · have ha : a=Fin.last n := Fin.ext h
      subst a
      have e (i : Fin n) : i.castSucc ≠ Fin.last n := by
        intro he
        have := congrArg Fin.val he
        simp only [Fin.coe_castSucc,Fin.val_last] at this
        omega
      simp [e]
    · let a' : Fin n := ⟨a.val,by omega⟩
      have ha : a=a'.castSucc := Fin.ext rfl
      have e : Fin.last n≠a'.castSucc := by
        intro he
        have := congrArg Fin.val he
        simp only [Fin.coe_castSucc,Fin.val_last] at this
        omega
      have pair (i : Fin n) : i.castSucc=a'.castSucc ↔ i=a' :=
        ⟨fun he => Fin.ext (congrArg (fun x : Fin (n+1) => x.val) he),fun he => congrArg Fin.castSucc he⟩
      rw [ha]
      simp only [pair,if_neg e,Nat.add_zero,ih]

theorem total_pick (a : Fin n) (f : Fin n → Nat) :
    total n (fun i => if i=a then f i else 0)=f a := by
  rw [← single a (f a)]
  apply total_ext
  intro i; by_cases e : i=a <;> simp [e]

theorem total_reindex (p : P (Fin n)) (f : Fin n → Nat) :
    total n (fun i => f (p i))=total n f := by
  let arr (i j : Fin n) := if j=p i then f j else 0
  have row (i : Fin n) : total n (arr i)=f (p i) := total_pick (p i) f
  have col (j : Fin n) : total n (fun i => arr i j)=f j := by
    have eq (i : Fin n) : j=p i ↔ i=p.rev j := by
      exact ⟨fun e => by rw [e]; simp,fun e => by rw [e]; simp⟩
    simp only [arr,eq,single]
  have h := total_swap arr
  simp only [row,col] at h
  exact h

theorem total_lt {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i)
    (a : Fin n) (ha : f a < g a) : total n f < total n g := by
  let b (i : Fin n) := if i=a then 1 else 0
  have hl : total n (fun i => f i + b i) ≤ total n g := by
    apply total_le; intro i
    by_cases e : i=a
    · subst i; simp [b]; omega
    · simpa [b,e] using h i
  rw [total_add f b] at hl
  have hb : total n b=1 := single a 1
  rw [hb] at hl
  exact hl

theorem total_bound {f : Fin n → Nat} {k : Nat} (h : ∀ i, f i ≤ k) :
    total n f ≤ n*k := by
  rw [← total_const]
  exact total_le h

theorem maximal {A : Type} (score : A → Nat) (a : A) (k : Nat) (h : ∀ b, score b ≤ k) :
    ∃ b, ∀ x, score x ≤ score b := by
  induction k with
  | zero => exact ⟨a,fun b => Nat.le_trans (h b) (Nat.zero_le _)⟩
  | succ k ih =>
    by_cases e : ∃ b, score b=k+1
    · obtain ⟨b,hb⟩ := e
      exact ⟨b,fun x => by rw [hb]; exact h x⟩
    exact ih (fun b => by have ne : score b ≠ k+1 := fun eq => e ⟨b,eq⟩; have := h b; omega)

end Rect
