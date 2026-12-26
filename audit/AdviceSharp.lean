-- SPDX-License-Identifier: MIT
-- 若额外知道 D 随尺寸非减，同一长度全部合法输入共用一个截点。
-- 这里仅假定多项式上界，不需要下界。真实拼图未使用此额外假定。
import AdviceCurve
set_option maxHeartbeats 800000
namespace SizeGate.Diagonal
open Threshold Mode
variable {D : Nat → Nat} {a t m n k u b z : Nat}

def Rising (D : Nat → Nat) := ∀ n u, 2≤n → n≤u → D n≤D u

theorem width_mono (h : k≤b) : width k≤width b :=
  width_le (Nat.lt_of_le_of_lt h (in_width _)) (width_pos _)

theorem page_order (inc : Rising D) (hn : 2≤n)
    (e : n+width k=u+width b) (h : b≤k) (yes : D u≤b) : D n≤k := by
  have w := width_mono h
  exact Nat.le_trans (inc _ _ hn (by omega)) (Nat.le_trans yes h)

def number (D : Nat → Nat) (m z : Nat) :=
  ∃ n, 2≤n ∧ n+width z+1=m ∧ D n≤z

-- 在闭区间 [0,B] 选择首个已有真查询的预算。若不存在则取 B。
theorem first (P : Nat → Prop) (B : Nat) :
    ∃ v, v≤B ∧ (v=B ∨ P v) ∧ ∀ z, P z → v≤z := by
  induction B with
  | zero => exact ⟨0,Nat.zero_le _,Or.inl rfl,fun z _ => Nat.zero_le z⟩
  | succ B ih =>
    obtain ⟨v,small,ok,minimal⟩ := ih
    by_cases pv : P v
    · exact ⟨v,Nat.le_succ_of_le small,Or.inr pv,minimal⟩
    have eq := ok.resolve_right pv
    refine ⟨B+1,Nat.le_refl _,Or.inl rfl,?_⟩
    intro z hz
    have a := minimal z hz
    have ne : v≠z := fun e => pv (e.symm ▸ hz)
    omega

def compareOne (v : Bits) (w : Tape) :=
  match parse unary w with
  | none => false
  | some (_,k) => decide (value v≤k)

theorem single (inc : Rising D) (hi : Upper D a t) (m : Nat) :
    ∃ v, v.length=t+a*width m+1 ∧ Accurate D compareOne m v := by
  let bound := 2^t*m^a
  obtain ⟨v,lim,caseV,minimal⟩ := first (number D m) bound
  have fit : v<2^(t+a*width m+1) := by
    have y := Nat.mul_le_mul_left (2^t) (Nat.pow_le_pow_left (Nat.le_of_lt (in_width m)) a)
    rw [← Nat.pow_mul,Nat.mul_comm (width m) a,← Nat.pow_add] at y
    exact Nat.lt_of_le_of_lt (Nat.le_trans lim y)
      (Nat.pow_lt_pow_of_lt (by decide) (Nat.lt_succ_self _))
  refine ⟨put _ v,put_len _ _,?_⟩
  intro w hw
  unfold compareOne Gate
  cases q : parse unary w with
  | none => simp
  | some y =>
    obtain ⟨n,k⟩ := y
    obtain ⟨hn,rfl⟩ := (parse_iff _ _ _ _).mp q
    rw [unary_len] at hw
    simp only [threshold,put_ok _ _ fit,decide_eq_true_eq]
    constructor
    · intro big
      rcases caseV with e|⟨u,_,eq,ok⟩
      · rw [e] at big
        exact Nat.le_trans (hi _ hn) (Nat.le_trans (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left (show n≤m by omega) a)) big)
      exact page_order inc hn (by omega) big ok
    intro yes
    exact minimal _ ⟨n,hn,hw,yes⟩

theorem curve_rising (F : Family) (ha : 2≤a) : Rising (curve F a) := by
  intro n u _ hu
  induction hu with
  | refl => exact Nat.le_refl _
  | @step u _ ih => exact Nat.le_trans ih (Nat.le_of_lt (strict_step F ha _))

-- 同一个显式序列既实现最坏信息量，又有相同首项系数的构造性通用解码器。
theorem sharp (F : Family) (ha : 2≤a) :
    ∃ D : Nat → Nat,
      Lower D a a ∧ Upper D a (a+3) ∧
      (∀ n, D n<D (n+1)) ∧
      (∀ n, delta D n≤delta D (n+1)) ∧
      (∀ n, 0<n → 11*n^(a-1)≤2^(a-1)*delta D n ∧ delta D n≤5*2^a*n^(a-1)) ∧
      (∀ m, ∃ v, v.length=(a+3)+a*width m+1 ∧ Accurate D compareOne m v) ∧
      (∀ i b, ∃ m, b<m ∧ ∀ v, Accurate D (F i) m v → a*(width m-a-5)≤v.length) := by
  obtain ⟨lo,hi⟩ := growth F ha
  exact ⟨curve F a,lo,hi,strict_step F ha,convex F ha,fun _ => derivative F ha,
    single (curve_rising F ha) hi,diagonal (curve_anchor F a)⟩

end SizeGate.Diagonal
#print axioms SizeGate.Diagonal.single
#print axioms SizeGate.Diagonal.sharp
