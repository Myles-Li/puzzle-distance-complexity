-- SPDX-License-Identifier: MIT
-- 矩形上的双轴环距离势。每行移动改变至多 n 枚牌，每列移动改变至多 m 枚。
import RectUpper
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
namespace Rect
open P
variable {m n k : Nat}

def cyc (a b : Fin n) :=
  min (TorusSweep.time n a.val b.val) (TorusSweep.time n b.val a.val)
@[simp] theorem cyc_diag (a : Fin n) : cyc a a=0 := by simp [cyc,TorusSweep.time]

theorem cyc_right (h : 2 ≤ n) (a b : Fin n) : cyc a (rot h b) ≤ cyc a b + 1 := by
  unfold cyc TorusSweep.time
  change min (if a.val ≤ TorusSweep.next n b.val then TorusSweep.next n b.val-a.val
               else n + TorusSweep.next n b.val-a.val)
             (if TorusSweep.next n b.val ≤ a.val then a.val-TorusSweep.next n b.val
               else n+a.val-TorusSweep.next n b.val) ≤ _
  unfold TorusSweep.next TorusSweep.roll
  split <;> split <;> split <;> split <;> split <;> omega

theorem cyc_left (h : 2 ≤ n) (a b : Fin n) : cyc a ((rot h).rev b) ≤ cyc a b + 1 := by
  unfold cyc TorusSweep.time
  change min (if a.val ≤ TorusSweep.previous n b.val then TorusSweep.previous n b.val-a.val
               else n + TorusSweep.previous n b.val-a.val)
             (if TorusSweep.previous n b.val ≤ a.val then a.val-TorusSweep.previous n b.val
               else n+a.val-TorusSweep.previous n b.val) ≤ _
  unfold TorusSweep.previous
  split <;> split <;> split <;> split <;> split <;> omega

def dx (p : Board m n) := mass (fun z => cyc z.2 (p z).2)
def dy (p : Board m n) := mass (fun z => cyc z.1 (p z).1)
def energy (p : Board m n) := dx p*m + dy p*n

theorem mass_le {f g : Grid m n → Nat} (h : ∀ x, f x ≤ g x) : mass f ≤ mass g :=
  total_le (fun i => total_le (fun j => h (i,j)))
theorem mass_add (f g : Grid m n → Nat) :
    mass (fun z => f z + g z)=mass f + mass g := by
  unfold mass
  simp only [total_add]
theorem mass_t (f : Grid m n → Nat) : mass (fun z => f z.swap)=mass f :=
  total_swap (fun i j => f (j,i))

theorem row_change (p : Board m n) (i : Fin m) (u : P (Fin n))
    (h : ∀ a b, cyc a (u b)≤cyc a b+1) :
    dx (R i u*p)≤dx p+n := by
  let w (z : Grid m n) := if z.1=i then 1 else 0
  have hw : mass w=n := by
    unfold mass
    have e (r : Fin m) : total n (fun c => w (r,c))=if r=i then n else 0 := by
      by_cases e : r=i <;> simp [w,e]
    simp only [e,single]
  let f (z : Grid m n) := cyc z.2 (p z).2
  have h1 : mass (fun z => f z + w (p z))=dx p+n := by
    rw [mass_add f (fun z => w (p z)),mass_reindex p w,hw]
    rfl
  unfold dx
  rw [show mass f+n=mass (fun z => f z+w (p z)) from h1.symm]
  apply mass_le
  intro z
  by_cases e : (p z).1=i
  · simpa [R_app,f,w,e] using h z.2 (p z).2
  simp [R_app,f,w,e]

theorem energy_tr (p : Board m n) : energy (tr p)=energy p := by
  have h1 : dx (tr p)=dy p := mass_t (fun z => cyc z.1 (p z).1)
  have h2 : dy (tr p)=dx p := mass_t (fun z => cyc z.2 (p z).2)
  unfold energy; rw [h1,h2,Nat.add_comm]

theorem energy_row (p : Board m n) (i : Fin m) (u : P (Fin n))
    (h : ∀ a b, cyc a (u b)≤cyc a b+1) :
    energy (R i u*p)≤energy p+m*n := by
  have he : dy (R i u*p)=dy p := rfl
  have hw := Nat.mul_le_mul_right m (row_change p i u h)
  rw [Nat.add_mul,Nat.mul_comm n m] at hw
  unfold energy; rw [he]; omega

theorem energy_col (p : Board m n) (j : Fin n) (u : P (Fin m))
    (h : ∀ a b, cyc a (u b)≤cyc a b+1) :
    energy (C j u*p)≤energy p+m*n := by
  have e := energy_row (tr p) j u h
  rw [← tr_C,← tr_mul,energy_tr,energy_tr,Nat.mul_comm n m] at e
  exact e

theorem energy_bound {p : Board m n} (h : Steps k p) :
    energy p ≤ k*(m*n) := by
  induction h with
  | nil => simp [energy,dx,dy,mass]
  | @snoc t p q _ b ih =>
    have step : energy (q*p)≤energy p+m*n := by
      cases b with
      | right i h => exact energy_row _ _ _ (cyc_right h)
      | left i h => exact energy_row _ _ _ (cyc_left h)
      | down j h => exact energy_col _ _ _ (cyc_right h)
      | up j h => exact energy_col _ _ _ (cyc_left h)
    rw [Nat.succ_mul t]; omega

end Rect
#print axioms Rect.energy_bound
