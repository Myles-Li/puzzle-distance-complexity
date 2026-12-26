-- SPDX-License-Identifier: MIT
-- 模截断允许正负输入位，所有低位先按绝对值求和，不假设二进制加法中不存在进位。
import CutFields
set_option maxHeartbeats 1300000
namespace LiteralLength

def Cover (d : Nat) (x : Int) (a : Nat) := ∃ y z : Int, x=y+2^d*z ∧ y.natAbs≤a

namespace Cover
variable {d a b : Nat} {x y : Int}

theorem exactPay (h : x.natAbs≤a) : Cover d x a := ⟨x,0,by simp,h⟩
theorem zero : Cover d 0 a := exactPay (Nat.zero_le _)

theorem add (h : Cover d x a) (g : Cover d y b) : Cover d (x+y) (a+b) := by
  obtain ⟨p,q,rfl,h⟩ := h
  obtain ⟨u,v,rfl,g⟩ := g
  refine ⟨p+u,q+v,?_,?_⟩
  · rw [Int.mul_add];omega
  omega

theorem neg (h : Cover d x a) : Cover d (-x) a := by
  obtain ⟨p,q,rfl,h⟩ := h
  exact ⟨-p,-q,by rw [Int.mul_neg];omega,by omega⟩

theorem sub (h : Cover d x a) (g : Cover d y b) : Cover d (x-y) (a+b) := by
  rw [Int.sub_eq_add_neg]
  exact h.add g.neg

theorem absTwo (e : Nat) : (2^e : Int).natAbs=2^e := by
  induction e with
  | zero => rfl
  | succ e ih => rw [Int.pow_succ,Int.natAbs_mul,ih,Nat.pow_succ];rfl

theorem two_add (d e : Nat) : (2:Int)^(d+e)=2^d*2^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [←Nat.add_assoc,Int.pow_succ,ih,Int.pow_succ (2:Int) e,Int.mul_assoc]

theorem power (d e : Nat) : Cover d (2^e:Int) (if e<d then 2^e else 0) := by
  by_cases h : e<d
  · rw [if_pos h]
    exact exactPay (Nat.le_of_eq (absTwo e))
  refine ⟨0,2^(e-d),?_,Nat.zero_le _⟩
  rw [Int.zero_add,←two_add,show d+(e-d)=e by omega]

theorem small (h : Cover d x a) (fit : 2*x.natAbs≤2^d) : x.natAbs≤a := by
  obtain ⟨p,q,h,g⟩ := h
  by_cases z : q=0
  · subst q; simp at h;rw [h];exact g
  have gain := Nat.le_mul_of_pos_right (2^d) (show 0<q.natAbs by omega)
  rw [←absTwo d,←Int.natAbs_mul] at gain
  rw [absTwo] at gain
  omega
end Cover

end LiteralLength
namespace LiteralLength
namespace Cover

theorem bit (w v : Wire) (i j d e f : Nat) :
    Cover d (bitValue w i e*bitValue v j f) (charge w v i j d e f) := by
  rcases w with _|⟨r,a⟩
  · rw [bitValue,Int.zero_mul];exact zero
  rcases v with _|⟨s,b⟩
  · rw [show bitValue none j f=0 by rfl,Int.mul_zero];exact zero
  by_cases u : r=i
  · by_cases t : s=j
    · have h := power d (e+f)
      rw [two_add] at h
      cases a <;> cases b <;>
        simp [bitValue,charge,useBit,t,u,Int.neg_mul,Int.mul_neg] <;> first | exact h | exact h.neg
    simp [bitValue,t];exact zero
  simp [bitValue,u];exact zero

theorem strip (w : Wire) (G : Field) (i j d e u : Nat) :
    Cover d (bitValue w i e * coeff G j u)
      (sum u (fun f => charge w (G f) i j d e f)) := by
  induction u with
  | zero => rw [coeff,Int.mul_zero];exact zero
  | succ u ih =>
    rw [sum,coeff,Int.mul_add]
    exact ih.add (bit _ _ _ _ _ _ _)

theorem full (F G : Field) (i j d s u : Nat) :
    Cover d (coeff F i s * coeff G j u) (low F G i j d s u) := by
  unfold low
  induction s with
  | zero => rw [coeff,Int.zero_mul];exact zero
  | succ s ih =>
    rw [sum,coeff,Int.add_mul]
    exact ih.add (strip _ _ _ _ _ _ _)
end Cover

def det (F G : Field) (s u i j : Nat) :=
  coeff G i u * coeff F j s - coeff F i s * coeff G j u

theorem truncate (F G : Field) (s u i j d : Nat)
    (h : 2*(det F G s u i j).natAbs≤2^d) :
    (det F G s u i j).natAbs≤low G F i j d u s + low F G i j d s u :=
  ((Cover.full G F i j d u s).sub (Cover.full F G i j d s u)).small h

end LiteralLength
#print axioms LiteralLength.truncate
