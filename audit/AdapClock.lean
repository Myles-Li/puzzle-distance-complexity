-- SPDX-License-Identifier: MIT
-- 任意固定 c 下的记录总数上界，自适应真实分支访问 c 种尺寸即可。
import AdapCharge
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
namespace SizeGate

def Poly.after : Poly → Poly → Poly
  | .arg,q => q
  | .lit k,_ => .lit k
  | .sum p r,q => .sum (p.after q) (r.after q)
  | .prod p r,q => .prod (p.after q) (r.after q)
def Poly.power (p : Poly) : Nat → Poly
  | 0 => .lit 1
  | c+1 => .prod (p.power c) p

@[simp] theorem Poly.after_eval (p q : Poly) (m : Nat) :
    (p.after q).eval m=p.eval (q.eval m) := by
  induction p with
  | arg => rfl
  | lit _ => rfl
  | sum _ _ a b => simp [Poly.after,Poly.eval,a,b]
  | prod _ _ a b => simp [Poly.after,Poly.eval,a,b]

@[simp] theorem Poly.power_eval (p : Poly) (c m : Nat) :
    (p.power c).eval m=(p.eval m)^c := by
  induction c with
  | zero => simp [Poly.power,Poly.eval]
  | succ c ih => simp [Poly.power,Poly.eval,ih,Nat.pow_succ]

namespace Adaptive
open Threshold Mode
variable {D : Nat → Nat} {p q t : Poly} {c L N z : Nat} {G : Generator} {C : Circuit}

theorem layer_price (up : Cap D p) (red : Reduction D G q t c)
    (C : Circuit) (j : Nat) (hj : j≤C.vars) :
    (measured G p q t c C j).2 ≤
      1+j*quota (priceH p q t c C) (total p q c C+1) (2*total p q c C) := by
  obtain ⟨_,fw⟩ := search_ok up red C
  let N := total p q c C
  let W := 2*N
  let H := priceH p q t c C
  induction j with
  | zero => simp [measured]
  | succ j ih =>
    let r := measured G p q t c C j
    let e := expand (child false j) (child true j) r.1
    let a := scan (makeRows G p q t c C) e
    let qs := queries (rows G p q t c C (j+1)) e
    let d := depth p q c C (j+1)
    let w := timedBucket d 0 qs
    have prev : r.2≤1+j*quota H (N+1) W := ih (by omega)
    have nr : r.1.length≤W := by
      dsimp only [r];rw [measured_eq]
      exact Nat.le_trans (fw j (by omega)) (Nat.min_le_right _ _)
    have ne : e.length≤2*W := by rw [show e.length=2*r.1.length from branch_len _ _]; omega
    have nq : qs.length≤H*(2*W) := Nat.le_trans (rows_le _ _ _ _ _ _ _ _) (Nat.mul_le_mul_left _ ne)
    have na : a≤H*(2*W) := Nat.le_trans (create_le _ _ _ _ _ _ _) (Nat.mul_le_mul_left _ ne)
    have nw : w.2≤1+(4*d+1)*qs.length := bucket_cost _ _ _
    have dh : d≤N+1 := width_small _
    have comp := Nat.mul_le_mul (show 4*d+1≤4*(N+1)+1 by omega) nq
    have sum : 1+r.1.length+2*e.length+a+w.2≤quota H (N+1) W := by
      unfold quota
      rw [show 4*(N+1)+2=4*(N+1)+1+1 by omega,Nat.add_mul (4*(N+1)+1) 1,Nat.one_mul]
      omega
    change r.2+1+r.1.length+2*e.length+a+w.2 ≤ 1+(j+1)*quota H (N+1) W
    rw [Nat.succ_mul j]
    omega

def numberPoly (p q : Poly) (c : Nat) : Poly :=
  (Poly.sum (.prod (.sum (p.after q) (.lit 1)) (.sum q (.lit 1))) (.lit 1)).power c

theorem number_size (p q : Poly) (c : Nat) (C : Circuit) :
    (numberPoly p q c).eval (size C)=total p q c C := by
  simp [numberPoly,total,slots,base,Poly.eval]

def boundPoly (p q t : Poly) (c : Nat) : Poly :=
  let N := numberPoly p q c
  let W := Poly.prod (.lit 2) N
  let D := Poly.sum N (.lit 1)
  let H := Poly.prod N (.sum (.lit (2+c)) (.prod t (.lit (1+c))))
  let Q := Poly.sum (.sum (.lit 2) (.prod (.lit 5) W))
    (.prod (.sum (.prod (.lit 4) D) (.lit 2)) (.prod H (.prod (.lit 2) W)))
  .sum (.sum (.lit 1) (.prod .arg Q)) W

theorem bound_size (p q t : Poly) (c : Nat) (C : Circuit) :
    (boundPoly p q t c).eval (size C)=
      traceBound (size C) (priceH p q t c C) (total p q c C+1) (2*total p q c C) := by
  simp only [boundPoly,Poly.eval,number_size]
  rfl

-- 量词次序刻意保留。算法只使用 G 与显式上界，没有 D 参数。
theorem poly_search (up : Cap D p) (red : Reduction D G q t c) (C : Circuit) :
    Correct C (timed G p q t c C).1 ∧
    (timed G p q t c C).2≤(boundPoly p q t c).eval (size C) := by
  obtain ⟨ok,fw⟩ := search_ok up red C
  rw [timed_eqM,bound_size]
  refine ⟨ok,?_⟩
  simp only [timed,measured_eq,traceBound]
  exact Nat.add_le_add
    (Nat.le_trans (layer_price up red C _ (Nat.le_refl _))
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (vars_le C)) _))
    (Nat.le_trans (fw _ (Nat.le_refl _)) (Nat.min_le_right _ _))

end Adaptive
end SizeGate
#print axioms SizeGate.Adaptive.layer_price
#print axioms SizeGate.Adaptive.bound_size
#print axioms SizeGate.Adaptive.poly_search
