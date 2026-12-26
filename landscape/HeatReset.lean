/-
SPDX-License-Identifier: MIT
失败后可按所见历史重挑参数。用两个正整数表示一次随机分支的权重，
用 p/q 表示命中率。每次只从相同初盘重开，首轮失败后的条件分布允许任意混合。
本文件先处理抽象条件概率，具体滑块事件见 HeatResetBoard。
-/
import Init
namespace Geo.Basin.Temp.Reset
set_option maxHeartbeats 1000000

-- k 是剩余次数上界。策略允许随时放弃。blend 可以递归表达任意有限有理混合。
-- restart 时先做一轮，失败才走 rest。失败的内部轨迹可再决定 rest 里的随机分支。
inductive Trials (single : Nat → Nat → Prop) : Nat → Nat → Nat → Prop where
  | stop (k : Nat) : Trials single k 0 1
  | blend {k a b p q u v : Nat} (ha : 0<a) (hb : 0<b)
      (left : Trials single k p q) (right : Trials single k u v) :
      Trials single k (a*p*v+b*u*q) ((a+b)*q*v)
  | restart {k u v p q : Nat} (first : single u v) (rest : Trials single k p q) :
      Trials single (k+1) (u*q+(v-u)*p) (v*q)

variable {single : Nat → Nat → Prop} {k a b p q u v c e : Nat}

def Hazard (single : Nat → Nat → Prop) (c e : Nat) :=
  ∀ u v, single u v → 0<v ∧ u≤v ∧ u*c≤v*e

theorem union (bounded : Hazard single c e) (plan : Trials single k p q) :
    0<q ∧ p≤q ∧ p*c≤q*(k*e) := by
  induction plan with
  | stop k => exact ⟨by decide,by decide,by simp⟩
  | @blend k a b p q u v ha hb _ _ left right =>
    obtain ⟨hq,hp,lp⟩ := left
    obtain ⟨hv,hu,ru⟩ := right
    refine ⟨Nat.mul_pos (Nat.mul_pos (by omega) hq) hv,?_,?_⟩
    · calc
        _ ≤ a*q*v+b*v*q := Nat.add_le_add
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp))
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu))
        _ = _ := by rw [Nat.add_mul,Nat.add_mul]; ac_rfl
    calc
      _ = a*v*(p*c)+b*q*(u*c) := by rw [Nat.add_mul]; ac_rfl
      _ ≤ a*v*(q*(k*e))+b*q*(v*(k*e)) := Nat.add_le_add
        (Nat.mul_le_mul_left _ lp) (Nat.mul_le_mul_left _ ru)
      _ = _ := by simp only [Nat.add_mul]; ac_rfl
  | @restart k u v p q first _ ih =>
    obtain ⟨hv,hu,ru⟩ := bounded _ _ first
    obtain ⟨hq,hp,lp⟩ := ih
    refine ⟨Nat.mul_pos hv hq,?_,?_⟩
    · calc
        _ ≤ u*q+(v-u)*q := Nat.add_le_add_left (Nat.mul_le_mul_left _ hp) _
        _ = _ := by rw [←Nat.add_mul,Nat.add_sub_of_le hu]
    calc
      _ = q*(u*c)+(v-u)*(p*c) := by rw [Nat.add_mul]; ac_rfl
      _ ≤ q*(v*e)+v*(q*(k*e)) := Nat.add_le_add (Nat.mul_le_mul_left _ ru)
        (Nat.mul_le_mul (Nat.sub_le _ _) lp)
      _ = _ := by rw [Nat.succ_mul,Nat.mul_add]; ac_rfl

#print axioms union
end Geo.Basin.Temp.Reset

namespace Geo.Basin.Temp.Reset
set_option maxHeartbeats 1000000
variable {single : Nat → Nat → Prop} {k p q c e : Nat}

-- 较紧的失败概率下界 ((c-e)/c)^k。无需各轮成功概率相同。
theorem product (bounded : Hazard single c e) (plan : Trials single k p q) :
    q*(c-e)^k ≤ (q-p)*c^k := by
  induction plan with
  | stop k =>
    simpa using Nat.pow_le_pow_left (Nat.sub_le c e) k
  | @blend k a b p q u v _ha _hb left right lp ru =>
    have hp := (union bounded left).2.1
    have hu := (union bounded right).2.1
    have split :
        (a+b)*q*v-(a*p*v+b*u*q)=a*v*(q-p)+b*q*(v-u) := by
      have eq : a*v*(q-p)+b*q*(v-u)+(a*p*v+b*u*q)=(a+b)*q*v := by
        calc
          _ = a*v*((q-p)+p)+b*q*((v-u)+u) := by rw [Nat.mul_add,Nat.mul_add]; ac_rfl
          _ = _ := by rw [Nat.sub_add_cancel hp,Nat.sub_add_cancel hu,Nat.add_mul,Nat.add_mul]; ac_rfl
      exact Nat.sub_eq_of_eq_add eq.symm
    rw [split,Nat.add_mul]
    calc
      _ = a*v*(q*(c-e)^k)+b*q*(v*(c-e)^k) := by simp only [Nat.add_mul]; ac_rfl
      _ ≤ a*v*((q-p)*c^k)+b*q*((v-u)*c^k) := Nat.add_le_add
        (Nat.mul_le_mul_left _ lp) (Nat.mul_le_mul_left _ ru)
      _ = _ := by rw [Nat.add_mul]; ac_rfl
  | @restart k u v p q first rest ih =>
    obtain ⟨_,hu,ru⟩ := bounded _ _ first
    have hp := (union bounded rest).2.1
    have pay : v*(c-e)≤(v-u)*c := by
      by_cases le : e≤c
      · have top : v*(c-e)+v*e=v*c := by rw [←Nat.mul_add,Nat.sub_add_cancel le]
        have bot : (v-u)*c+u*c=v*c := by rw [←Nat.add_mul,Nat.sub_add_cancel hu]
        omega
      rw [Nat.sub_eq_zero_of_le (by omega),Nat.mul_zero]
      exact Nat.zero_le _
    have split : v*q-(u*q+(v-u)*p)=(v-u)*(q-p) := by
      apply Nat.sub_eq_of_eq_add
      calc
        _ = ((v-u)+u)*q := by rw [Nat.sub_add_cancel hu]
        _ = (v-u)*((q-p)+p)+u*q := by rw [Nat.sub_add_cancel hp,Nat.add_mul]
        _ = _ := by rw [Nat.mul_add]; ac_rfl
    rw [split,Nat.pow_succ,Nat.pow_succ]
    calc
      _ = v*(c-e)*(q*(c-e)^k) := by ac_rfl
      _ ≤ (v-u)*c*((q-p)*c^k) := Nat.mul_le_mul pay ih
      _ = _ := by ac_rfl

#print axioms product
end Geo.Basin.Temp.Reset
