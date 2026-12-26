/-
SPDX-License-Identifier: MIT
每次比较一个固定无限比特串，未比较完全的结果均可保守地算为成功。
各轮精度可随历史不同。对每个精度给出统一上界，继而对任意有理下界消去误差。
-/
import HeatResetBoard
import TempReal
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin.Temp.Reset
open Heat
set_option maxHeartbeats 1150000
noncomputable section
open Classical
variable {n r k a b p q u v c e j t : Nat} {x : Normal n} {V : List (Normal n)}

def Approx (V : List (Normal n)) (x : Normal n) (r j u v : Nat) :=
  0<v ∧ ∃ (s : Stream) (m : Nat), r/2+j+1≤m ∧
    u*Temp.mass (ticks r) m ≤ v*Temp.upper V x s (ticks r) m

theorem covering (V : List (Normal n)) (x : Normal n) (s : Stream) (wide : r/2+j+1≤t) :
    Approx V x r j (Temp.upper V x s (ticks r) t) (Temp.mass (ticks r) t) :=
  ⟨Nat.pow_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))),s,t,wide,
    Nat.le_of_eq (Nat.mul_comm _ _)⟩

theorem approximate (h : FullSet V) (good : RealSlow x r) (j : Nat) :
    Hazard (Approx V x r j) (2^r*2^j) (2^j+2^r) := by
  intro u v trial
  obtain ⟨den,s,m,wide,sub⟩ := trial
  have pos : 0<Temp.mass (ticks r) m :=
    Nat.pow_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
  have inRange : u≤v := by
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [Nat.mul_comm _ u,Nat.mul_comm _ v]
    exact Nat.le_trans sub (Nat.mul_le_mul_left v (Nat.sub_le _ _))
  refine ⟨den,inRange,transfer pos sub ?_⟩
  rw [Nat.mul_comm, Nat.mul_assoc, Nat.mul_comm (Temp.mass _ _)]
  exact good V h s j m wide

theorem finite_cover (h : FullSet V) (good : RealSlow x r)
    (plan : Trials (Approx V x r j) k p q) :
    0<q ∧ p≤q ∧ p*(2^r*2^j)≤q*(k*(2^j+2^r)) :=
  union (approximate h good j) plan

-- 若每个精度 j 都有一棵上包络树，则整体成功率的每一个有理下界也满足精确界。
-- 允许树、混合权、所用温度、实际比较位数都依赖于 j。
def Lower (V : List (Normal n)) (x : Normal n) (r k u v : Nat) :=
  0<v ∧ ∀ j, ∃ p q, Trials (Approx V x r j) k p q ∧ u*q≤v*p

theorem grow (j : Nat) : j<2^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Nat.pow_succ]
    omega

theorem real (h : FullSet V) (good : RealSlow x r) (lo : Lower V x r k u v) :
    u*2^r≤v*k := by
  let j := v*k*2^r
  obtain ⟨p,q,tree,sub⟩ := lo.2 j
  obtain ⟨pos,_,base⟩ := finite_cover h good tree
  have bound := transfer pos sub base
  have clean : (u*2^r)*2^j ≤ (v*k)*2^j+j := by
    rw [Nat.mul_assoc]
    apply Nat.le_trans bound
    exact Nat.le_of_eq (by dsimp only [j];rw [←Nat.mul_assoc,Nat.mul_add])
  have enough := grow j
  apply Nat.le_of_not_lt
  intro fail
  have err := Nat.mul_le_mul_right (2^j) (Nat.succ_le_of_lt fail)
  rw [Nat.succ_mul] at err
  omega

#print axioms finite_cover
#print axioms real
end
end Geo.Basin.Temp.Reset

namespace Geo.Basin.Temp.Reset
open Heat
noncomputable section
open Classical
set_option maxHeartbeats 1200000

-- 只用原来那一组例外盘。所有重启次数、随机策略和精度共用同一例外集。
theorem typical_restart {n L : Nat} (large : 128≤L) (lo : 2^L≤n) (hi : n<2^(L+1)) :
    let r := groups n L
    let s := options n L
    let W := Heat.members n r (4*s)
    let bad := Temp.exceptions W r
    W.length=(4*s)^r ∧ bad.length*4^r<W.length ∧
    ∀ x∈W, x∉bad → ∀ V, FullSet V → ∀ k p q,
      (Trials (Episode V x r) k p q →
        p*2^r≤q*k ∧ q*(2^r-1)^k≤(q-p)*(2^r)^k) ∧
      (∀ j, Trials (Approx V x r j) k p q → p*(2^r*2^j)≤q*(k*(2^j+2^r))) ∧
      (Lower V x r k p q → p*2^r≤q*k) := by
  let r := groups n L
  let s := options n L
  let W := Heat.members n r (4*s)
  obtain ⟨_,len,few,facts⟩ := Temp.typical large lo hi
  refine ⟨len,few,?_⟩
  intro x m ok V h k p q
  have good : Slow x r := Classical.byContradiction fun worse =>
    ok ((Temp.member (V:=W) (p:=fun y => ¬Slow y r)).mpr ⟨m,worse⟩)
  have bits := Temp.binary (facts x m).1 good
  exact ⟨fun tr => (rational h good tr).2.2,
    fun _ tr => (finite_cover h bits tr).2.2,real h bits⟩

#print axioms typical_restart
end
end Geo.Basin.Temp.Reset
