/-
SPDX-License-Identifier: MIT
严格阈值分量的体积。上界允许空格与其余所有格同时改变，
对整条路径已经证明的顶部封闭性把位移费用限制在 R 以内。
-/
import BasinVolume
import BasinSlice
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin
set_option maxHeartbeats 1000000
variable {n u k j h m : Nat} {x y : Normal n}

theorem ball_bound (u k : Nat) : ball u k≤(u+1)^k := by
  induction u generalizing k with
  | zero => simp [ball]
  | succ u ih =>
    cases k with
    | zero => simp [ball_zero]
    | succ k =>
      have top := Nat.add_le_add (ih (k+1)) (ih k)
      rw [ball]
      apply Nat.le_trans top
      rw [Nat.pow_succ,Nat.pow_succ,←Nat.mul_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)

def VolumeAtMost (n R b : Nat) (x : Normal n) :=
  ∀ t, ∀ Y : Fin t → Normal n, (∀ i, Inside n R x (Y i)) →
    (∀ i j, Y i=Y j → i=j) → t≤b

def mass (n R : Nat) := R*(16^R*(n*n+1)^(R/2))

def Index (x y : Normal n) (R id : Nat) := ∃ h k,
  h<R ∧ Ink.Ticket x y 0 h k ∧ id=h+R*k

variable {R t : Nat}

theorem Index.small (a : Index x y R t) : t<mass n R := by
  obtain ⟨h,k,e,ticket,rfl⟩ := a
  have f := ticket.small
  rw [Nat.sub_zero] at f
  have aux : ball (n*n) (h/2)≤(n*n+1)^(R/2) :=
    Nat.le_trans (ball_bound _ _) (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
  have bound := Nat.lt_of_lt_of_le f
    (Nat.mul_le_mul (Nat.pow_le_pow_right (show 0<16 by decide) (Nat.le_of_lt e)) aux)
  have last := Nat.mul_le_mul_left R (Nat.succ_le_of_lt bound)
  rw [Nat.mul_succ] at last
  unfold mass
  omega

theorem Index.inj {z : Normal n} (ox : Filled n x) (oy : Filled n y) (oz : Filled n z)
    (a : Index x y R t) (b : Index x z R t) : y=z := by
  obtain ⟨h,k,lt,p,atP⟩ := a
  obtain ⟨g,l,low,q,atQ⟩ := b
  have e := atP.symm.trans atQ
  have pos : 0<R := by omega
  have d := congrArg (fun t : Nat => t/R) e
  dsimp only at d
  rw [Nat.add_mul_div_left _ _ pos,Nat.add_mul_div_left _ _ pos,
    Nat.div_eq_of_lt lt,Nat.div_eq_of_lt low] at d
  have kl : k=l := by omega
  subst l
  have hg := Nat.add_right_cancel e
  subst g
  exact Ink.Ticket.inj ox oy oz p q

theorem volume_upper (ok : Filled n x) (top : topClear n m x) :
    VolumeAtMost n (m-1) (mass n (m-1)) x := by
  intro t Y inside inj
  have many (i : Fin t) : Filled n (Y i) ∧ ∃ k, Index x (Y i) (m-1) k := by
    obtain ⟨j,path⟩ := inside i
    have endOk := walk_full ok path.path
    have acc := account top (stays ok top path)
    have low := path.last
    obtain ⟨k,number⟩ := Ink.ticket ok endOk rfl (Nat.zero_le _)
    exact ⟨endOk,_,_,k,by omega,number,rfl⟩
  let f := fun i => Classical.choose (many i).2
  have valid (i) : Index x (Y i) (m-1) (f i) := Classical.choose_spec (many i).2
  apply Ink.distinct_bound f (fun i => (valid i).small)
  intro i j e
  exact inj i j (Index.inj ok (many i).1 (many j).1 (valid i) (e.symm ▸ valid j))

#print axioms volume_upper
end Geo.Basin
