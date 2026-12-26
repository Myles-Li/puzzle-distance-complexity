-- SPDX-License-Identifier: MIT
-- 分方向保留移动次数与空格位移的奇偶性。边长除以 4 余 1 时，由此再多两步。
import Floor
namespace SizeFloor
open SlideCore Freight SharedLine PatternSearch
variable {n k : Nat} {A B : Board} {s t : Cell}

-- 记录上下与左右的实际步数。Run 只保证预算，可能没有用尽。
theorem countAxes (r : Run n A B s t k) :
    ∃ v h : Nat, v+h ≤ k ∧ (s.1+v)%2 = t.1%2 ∧ (s.2+h)%2 = t.2%2 ∧
      inv (reading n false A s) ≤ inv (reading n false B t) + (n-1)*v ∧
      inv (reading n true A s) ≤ inv (reading n true B t) + (n-1)*h := by
  induction r with
  | stop _ => exact ⟨0,0,by simp⟩
  | @step A B s u t k hs hu ad _ ih =>
    obtain ⟨v,h,b,p,q,x,y⟩ := ih
    rcases axisStep A hs hu ad with ⟨j,e,move,f⟩|⟨j,e,move,f⟩
    · have a := oneJump j
      refine ⟨v+1,h,by omega,by omega,by omega,?_,?_⟩
      · rw [Nat.mul_succ]
        omega
      · rw [e]
        exact y
    · have a := oneJump j
      refine ⟨v,h+1,by omega,by omega,by omega,?_,?_⟩
      · rw [e]
        exact x
      · rw [Nat.mul_succ]
        omega

-- 每个方向至少需要 (n+1)(n²−2)/2 步。为避免整数除法，两侧同乘二。
private theorem perAxis (hn : 2 ≤ n) (v : Nat)
    (h : inv (rev (n*n-1)) ≤ (n-1)*v) : (n+1)*(n*n-2) ≤ v+v := by
  have lo := Nat.le_mul_of_pos_right n (by omega : 0<n)
  have e := inv_rev (n*n-2)
  rw [show n*n-2+1=n*n-1 by omega] at e
  have f : (n-1)*(n+1) = n*n-1 := by
    have l := Nat.succ_mul (n-1) n
    rw [show (n-1).succ=n by omega] at l
    rw [Nat.mul_succ]
    omega
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<n-1)
  rw [← Nat.mul_assoc, f, Nat.mul_add (n-1) v]
  omega

-- 起点与终点的每个坐标相差 n−1。若 n≡1 (mod 4)，移动次数必须为偶数，
-- 而配对法给出的单轴下界恰为奇数。两个方向各自向上取整。
private theorem roundUp (hn : 3 ≤ n) (hm : n%4=1) {v : Nat}
    (p : v%2=(n-1)%2) (h : (n+1)*(n*n-2) ≤ v+v) :
    n^3+n^2 ≤ v+v+2*n := by
  have lo := Nat.le_mul_of_pos_right n (by omega : 0<n)
  have sq : n*n%4=1 := by rw [Nat.mul_mod,hm]
  have mod : (n+1)*(n*n-2)%4=2 := by
    rw [Nat.mul_mod, show (n+1)%4=2 by omega, show (n*n-2)%4=3 by omega]
  have q : (n+1)*(n*n-2)+2 ≤ v+v := by omega
  have e : (n+1)*(n*n-2)+(n+1)*2 = (n+1)*(n*n) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  rw [Nat.succ_mul n (n*n),← Nat.mul_assoc n n n] at e
  rw [Nat.pow_succ,Nat.pow_two]
  omega

theorem halfPlusTwo (hn : 3 ≤ n) (hm : n%4=1)
    (spin : ∀ p, inside n p → A p = Freight.spin n p)
    (r : Run n A id origin (corner n) k) : n^3+n^2 ≤ k+2*n := by
  obtain ⟨v,h,b,p,q,x,y⟩ := countAxes r
  have pos : 0<n := by omega
  simp only [readHalf pos _ spin,readGoal pos,asc_inv,Nat.zero_add] at x y
  simp only [origin,corner,Nat.zero_add] at p q
  have u := roundUp hn hm p (perAxis (by omega) _ x)
  have w := roundUp hn hm q (perAxis (by omega) _ y)
  omega

theorem majorPlusTwo (hn : 3 ≤ n) (hm : n%4=1) (h : Major n k) :
    n^3+n^2 ≤ k+2*n := by
  obtain ⟨A,s,e⟩ := reach hn
  exact halfPlusTwo hn hm e (h A origin s)

-- 五阶的特例只使用上述逐阶结论，不需要输入任何候选值。
theorem fiveFloor :
    ∃ A d, (∀ p, inside 5 p → A p = spin 5 p) ∧
      Finishing.Best 5 A origin d ∧ md 5 A origin = 112 ∧ 140 ≤ d := by
  obtain ⟨A,⟨_,r⟩,e⟩ := reach (by decide : 3 ≤ 5)
  obtain ⟨d,b⟩ := Finishing.exists_best r
  have l := halfPlusTwo (by decide : 3 ≤ 5) (by decide) e b.1
  have m := exactMD (by decide : 0 < 5) e
  change md 5 A origin + 8 + 5 = 125 at m
  change 150 ≤ d+10 at l
  exact ⟨A,d,e,b,by omega,by omega⟩

#print axioms fiveFloor
#print axioms countAxes
#print axioms halfPlusTwo
#print axioms majorPlusTwo
end SizeFloor
