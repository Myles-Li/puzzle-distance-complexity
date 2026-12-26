-- 费用多项式的正系数演算。每次乘法相加次数，每次加法逐项取较大次数。
import sparse.ScaleGap
namespace Ticket.Scale
open SlideCore SharedGrid Freight Rated RatedLine
variable {n u h i j x y z p q a b c d r s t f g : Nat}

structure Est (u h x d r c : Nat) : Prop where
  pos : 0<u
  cap : x≤c*(u^d*((h+1)^r))

namespace Est

theorem mono (e : Est u h x d r c) (d' : d≤p) (r' : r≤q) (c' : c≤a) :
    Est u h x p q a :=
  ⟨e.pos,Nat.le_trans e.cap (Nat.mul_le_mul c' (Nat.mul_le_mul
    (Nat.pow_le_pow_right e.pos d') (Nat.pow_le_pow_right (by omega) r')))⟩

theorem mul (e : Est u h x d r c) (w : Est u h y p q a) :
    Est u h (x*y) (d+p) (r+q) (c*a) := by
  refine ⟨e.pos,Nat.le_trans (Nat.mul_le_mul e.cap w.cap) (Nat.le_of_eq ?_)⟩
  rw [Nat.pow_add,Nat.pow_add]
  simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem add (e : Est u h x d r c) (w : Est u h y p q a) :
    Est u h (x+y) (max d p) (max r q) (c+a) := by
  refine ⟨e.pos,?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add (e.mono (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_refl _)).cap
    (w.mono (Nat.le_max_right _ _) (Nat.le_max_right _ _) (Nat.le_refl _)).cap

theorem small (e : Est u h x d r c) (le : y≤x) : Est u h y d r c :=
  ⟨e.pos,Nat.le_trans le e.cap⟩

theorem simplify (e : Est u h x d 0 c) : x≤c*u^d := by
  simpa only [Nat.pow_zero,Nat.mul_one] using e.cap

theorem easy (h : Nat) (pos : 0<u) (e : x≤c*u^d) : Est u h x d 0 c :=
  ⟨pos,by simpa only [Nat.pow_zero,Nat.mul_one] using e⟩

theorem exactPow (h d : Nat) (pos : 0<u) : Est u h (u^d) d 0 1 :=
  easy _ pos (Nat.le_of_eq (Nat.one_mul _).symm)

theorem num (h v : Nat) (pos : 0<u) : Est u h v 0 0 v :=
  easy _ pos (by simp)

theorem ylog (h : Nat) (pos : 0<u) : Est u h (h+1) 0 1 1 :=
  ⟨pos,by simp⟩

end Est
namespace Big
abbrev Amount (u n x d r c : Nat) := Est u (height n) x d r c

theorem number (e : Big n u) (v : Nat) : Amount u n v 0 0 v := Est.num _ v e.pos
theorem side (e : Big n u) : Amount u n n 17 0 2 := Est.easy _ e.pos e.upper
theorem bin (e : Big n u) : Amount u n (bins u) 8 0 1 := Est.exactPow _ _ e.pos
theorem wideB (e : Big n u) : Amount u n (bulk n u) 9 0 2 := Est.easy _ e.pos e.bulk_hi
theorem thinB (e : Big n u) : Amount u n (bulk n u-4) 9 0 2 := e.wideB.small (Nat.sub_le _ _)
theorem step (e : Big n u) : Amount u n (pitch n u) 8 0 2 := Est.easy _ e.pos e.pitch_hi
theorem W (e : Big n u) : Amount u n (packets n u) 9 0 2 := Est.easy _ e.pos e.limits.2.1
theorem J (e : Big n u) : Amount u n (stages u) 5 0 1 := Est.exactPow _ _ e.pos
theorem H (e : Big n u) : Amount u n (high u) 8 0 100000 := (e.number 100000).mul e.bin
theorem level (e : Big n u) : Amount u n (height n+1) 0 1 1 := Est.ylog _ e.pos
theorem P (e : Big n u) : Amount u n (phases u) 4 0 1 := by
  rw [phases,←Nat.pow_two u,←Nat.pow_add];exact Est.exactPow _ _ e.pos
theorem G (e : Big n u) : Amount u n (bursts u (stages u)) 9 0 1 := e.P.mul e.J
theorem cards (e : Big n u) : Amount u n (N n u) 34 0 4 :=
  (e.side.mul e.side).small (by have := e.dummy;omega)
theorem slots (e : Big n u) : Amount u n (n*n-N n u) 25 0 23 := Est.easy _ e.pos e.slack
theorem hidden (e : Big n u) : Amount u n
    (Trip.allSpill (bins u) (bulk n u) u (pitch n u) (Q n u)) 35 0 212 :=
  Est.easy _ e.pos e.spill

#print axioms hidden
end Big
end Ticket.Scale
