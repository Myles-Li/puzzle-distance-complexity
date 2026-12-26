-- SPDX-License-Identifier: MIT
-- 采用移位后的 Erdős--Turán 刻度。素数可从线性范围内选取。
import PrimeCancel
set_option maxHeartbeats 1600000
noncomputable section
namespace SquareProjection
variable {m i j k l : Nat}

def Q (m : Nat) := Classical.choose (SmallPrime.exists_prime m)
theorem prime (m : Nat) :
    m<Q m ∧ 64<Q m ∧ Q m≤128*(m+64) ∧ SmallPrime.Prime (Q m) :=
  Classical.choose_spec (SmallPrime.exists_prime m)

def G (m : Nat) := (2*Q m)*(m+1)
def f (m i : Nat) := 2*G m+2*Q m*i+(i*i)%(Q m)

theorem residue (m i : Nat) : (i*i)%(Q m)<Q m :=
  Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (prime m).1)

theorem bigG (m : Nat) : 2*Q m≤G m := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem sizeG (m : Nat) : 0<G m := by
  have := bigG m; have := prime m;omega

theorem mark_band (hi : i<m) : 2*G m≤f m i ∧ f m i<3*G m := by
  have h := Nat.mul_le_mul_left (2*Q m) (show i+1≤m from hi)
  rw [Nat.mul_succ] at h
  have a := residue m i
  have b := Nat.zero_le (2*Q m*i)
  unfold f G
  rw [Nat.mul_succ (2*Q m) m]
  omega

theorem spaced (h : i<j) (m : Nat) : f m i+Q m<f m j := by
  have u := Nat.mul_le_mul_left (2*Q m) (show i+1≤j from h)
  rw [Nat.mul_succ] at u
  have a := residue m i
  have b := Nat.zero_le ((j*j)%(Q m))
  unfold f
  omega

theorem mark_lt (h : i<j) (_hj : j<m) : f m i<f m j := by
  have := spaced h m;omega

theorem gap_unique (h : i<j) (hj : j<m) (g : k<l) (hl : l<m)
    (eq : f m j-f m i=f m l-f m k) : i=k ∧ j=l := by
  let d := j-i
  let c := l-k
  have u := spaced h m
  have v := spaced g m
  have a := residue m i
  have b := residue m j
  have t := residue m k
  have w := residue m l
  have w₁ : 2*Q m*j=2*Q m*i+2*Q m*d := by rw [←Nat.mul_add,show i+d=j by dsimp only [d];omega]
  have w₂ : 2*Q m*l=2*Q m*k+2*Q m*c := by rw [←Nat.mul_add,show k+c=l by dsimp only [c];omega]
  unfold f at eq u v
  have le : d=c := by
    by_cases less : d<c
    · have z := Nat.mul_le_mul_left (2*Q m) (show d+1≤c from less)
      rw [Nat.mul_succ] at z;omega
    by_cases more : c<d
    · have z := Nat.mul_le_mul_left (2*Q m) (show c+1≤d from more)
      rw [Nat.mul_succ] at z;omega
    omega
  have e : ((i+d)*(i+d))%Q m+(k*k)%Q m=((k+d)*(k+d))%Q m+(i*i)%Q m := by
    rw [le] at w₁
    rw [show i+d=j by dsimp only [d];omega,
      show k+d=l by rw [le];dsimp only [c];omega]
    omega
  have p := prime m
  have z : 0<d := by dsimp only [d];omega
  have y : d<Q m := by dsimp only [d];omega
  by_cases ink : i<k
  · exact False.elim (SmallPrime.recover p.2.2.2 (by omega) ink (by omega) z y e)
  by_cases kin : k<i
  · exact False.elim (SmallPrime.recover p.2.2.2 (by omega) kin (by omega) z y e.symm)
  dsimp only [d,c] at le
  omega

end SquareProjection
end
#print axioms SquareProjection.gap_unique
