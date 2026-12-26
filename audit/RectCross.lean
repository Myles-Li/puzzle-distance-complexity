-- SPDX-License-Identifier: MIT
-- 固定直角三循环连接横、纵换位；任意两个换位的积有线性字长。
import RectPairs
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
namespace Rect
open P
variable {m n : Nat}

theorem back_zero (h : 2 ≤ n) : (rot h).rev (one h)=zero h := by
  rw [← rot_zero h,rev_apply]
theorem back_ne {h : 2 ≤ n} {x : Fin n} (e : x ≠ one h) : (rot h).rev x≠zero h := by
  intro d; apply e; rw [← rot_zero h,← d,apply_rev]
theorem one_ne (h : 2 ≤ n) : one h≠zero h := Ne.symm (zero_ne h)

theorem elbow (hm : 2 ≤ m) (hn : 2 ≤ n) : Short 4 (vref hm hn*href hm hn) := by
  let a := R (zero hm) (rot hn)
  let b := C (zero hn) (rot hm)
  have wa : Short 1 a := Short.unit (.right _ hn)
  have wb : Short 1 b := Short.unit (.down _ hm)
  have eq : a*b*a.rev*b.rev=vref hm hn*href hm hn := by
    apply P.ext; rintro ⟨r,c⟩
    simp only [a,b,vref,href,mul_apply,R_rev,C_rev]
    by_cases er : r=zero hm
    · subst r
      by_cases ec : c=zero hn
      · subst c
        rw [C_here,R_skip _ _ (prev_ne hm _),C_here,apply_rev,R_here,
            rot_zero,R_here,sw_left,C_skip _ _ (one_ne hn)]
      by_cases d : c=one hn
      · subst c
        rw [C_skip _ _ ec,R_here,back_zero,C_here,rot_zero,R_skip _ _ (one_ne hm),
            R_here,sw_right,C_here,sw_left]
      rw [C_skip _ _ ec,R_here,C_skip _ _ (back_ne d),R_here,apply_rev,
          R_here,sw_other ec d,C_skip _ _ ec]
    by_cases ec : c=zero hn
    · subst c
      by_cases d : r=one hm
      · subst r
        rw [C_here,back_zero,R_here,C_skip _ _ (prev_ne hn _),R_here,apply_rev,
            R_skip _ _ er,C_here,sw_right]
      rw [C_here,R_skip _ _ (back_ne d),C_here,apply_rev,R_skip _ _ er,
          R_skip _ _ er,C_here,sw_other er d]
    rw [C_skip _ _ ec,R_skip _ _ er,C_skip _ _ ec,R_skip _ _ er,R_skip _ _ er,C_skip _ _ ec]
  rw [← eq]
  exact ((wa.mul wb).mul wa.rev).mul wb.rev

theorem col_href (hm : 2 ≤ m) (hn : 2 ≤ n) (j : Fin n) {x y : Fin m} (e : x≠y) :
    Short (11*(m*n)) (C j (sw x y)*href hm hn) := by
  have w := (col_ref hm hn j e).mul (elbow hm hn)
  rw [assoc,← assoc (vref hm hn),vref_sq,one_mul] at w
  apply w.extend
  have h : 2*2≤m*n := Nat.mul_le_mul hm hn
  omega

theorem two_ref {k l : Nat} {p q : Board m n} {hm : 2 ≤ m} {hn : 2 ≤ n}
    (u : Short k (p*href hm hn)) (v : Short l (q*href hm hn)) :
    Short (k+l) (p*q.rev) := by
  have w := u.mul v.rev
  rw [rev_mul,assoc,cancel_rev_assoc] at w
  exact w

theorem sw_ref (hm : 2 ≤ m) (hn : 2 ≤ n) {x y : Grid m n} (e : x≠y) :
    Short (31*(m*n)) (sw x y*href hm hn) := by
  obtain ⟨r,c⟩ := x; obtain ⟨s,d⟩ := y
  by_cases a : r=s
  · subst s
    have b : c≠d := by intro b; subst d; contradiction
    rw [← R_sw]
    exact (row_ref hm hn r b).extend (Nat.mul_le_mul_right _ (by decide))
  have v := col_href hm hn d a
  have ce : C d (sw r s)=sw (r,d) (s,d) := by
    have q := congrArg tr (R_sw d r s)
    rw [tr_R,tr_sw] at q
    exact q
  rw [ce] at v
  by_cases b : c=d
  · subst c; exact v.extend (Nat.mul_le_mul_right _ (by decide))
  have u := row_ref hm hn r b
  rw [R_sw] at u
  have w := (two_ref u v).mul u
  let h := sw (r,c) (r,d)
  have ne : (s,d)≠(r,c) := by simp [Ne.symm a]
  have nf : (s,d)≠(r,d) := by simp [Ne.symm a]
  have he : h (s,d)=(s,d) := sw_other ne nf
  have g : h*sw (r,d) (s,d)*h=sw (r,c) (s,d) := by
    rw [sw_comm h (r,d) (s,d),he,show h (r,d)=(r,c) from sw_right _ _,assoc,
        show h*h=1 from sw_sq _ _,mul_one]
  rw [sw_rev,← assoc _ _ (href hm hn),g] at w
  exact w.extend (by omega)

theorem two_sw (hm : 2 ≤ m) (hn : 2 ≤ n) {x y a b : Grid m n} (e : x≠y) (g : a≠b) :
    Short (62*(m*n)) (sw x y * sw a b) := by
  have w := two_ref (sw_ref hm hn e) (sw_ref hm hn g)
  rw [sw_rev] at w
  exact w.extend (by omega)

end Rect
#print axioms Rect.elbow
#print axioms Rect.two_sw
