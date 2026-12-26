-- 由对调流量求严格均值和平均绝对偏差上界。均值均按分母 n 放大。
import sparse.SampleFlux
namespace SampleFlux
open SharedLine (total total_mono total_add total_mul total_const total_change)
variable {n M u v i j : Nat} {f : Bits} {F : Pool}
abbrev found (n : Nat) (F : Pool) (f : Bits) (a : Nat) := hits n f (F a)

theorem identity (H : Uniform M n v F) (U : tally n f=u) (a : Nat) (ha : a<M) :
    down n u v (found n F f a) + u*v =
      up u v (found n F f a) + n*found n F f a := by
  have t := parts n f (F a)
  have q := H.count _ ha
  unfold found
  exact linear (by omega) (by omega) (by omega)

theorem mean (H : Uniform M n v F) (U : tally n f=u) :
    n * total M (found n F f) = M*(u*v) := by
  have z := flux H U (fun _ => 1)
  simp only [Nat.mul_one] at z
  have i := total_change M (fun a ha => identity H U a ha)
  rw [total_add,total_add,total_const,total_mul] at i
  change n * total M (fun a => hits n f (F a)) = _
  simp only [found,z] at i
  omega

theorem second (H : Uniform M n v F) (U : tally n f=u) :
    n * total M (fun a => found n F f a * found n F f a) =
      u*v * total M (found n F f) + total M (fun a => up u v (found n F f a)) := by
  let X := found n F f
  have z : total M (fun a => down n u v (X a) * X a) =
      total M (fun a => up u v (X a) * X a) + total M (fun a => up u v (X a)) := by
    have a := flux H U id
    simp only [id_eq,Nat.mul_add,Nat.mul_one,total_add] at a
    exact a
  have w : total M (fun a => down n u v (X a) * X a + u*v * X a) =
      total M (fun a => up u v (X a) * X a + n * (X a * X a)) := by
    apply total_change
    intro a ha
    rw [←Nat.add_mul,identity H U _ ha,Nat.add_mul,Nat.mul_assoc n]
  rw [total_add,total_add,z,total_mul,total_mul] at w
  change n * total M (fun a => X a * X a) = u*v * total M (fun a => X a) +
    total M (fun a => up u v (X a))
  omega

def gap (x y : Nat) := (x-y)+(y-x)

theorem square (x y : Nat) :
    gap x y * gap x y + (y*x+y*x) = x*x + y*y := by
  by_cases ge : y≤x
  · have u := congrArg (fun t => t*x) (show x=x-y+y by omega)
    have v := congrArg (fun t => (x-y)*t) (show x=x-y+y by omega)
    have w := congrArg (fun t => y*t) (show x=x-y+y by omega)
    simp only [Nat.mul_add,Nat.add_mul] at u v w
    rw [Nat.mul_comm (x-y) y] at v
    rw [gap,Nat.sub_eq_zero_of_le ge,Nat.add_zero]
    omega
  have u := congrArg (fun t => t*y) (show y=y-x+x by omega)
  have v := congrArg (fun t => (y-x)*t) (show y=y-x+x by omega)
  have w := congrArg (fun t => x*t) (show y=y-x+x by omega)
  simp only [Nat.mul_add,Nat.add_mul] at u v w
  rw [Nat.mul_comm (y-x) x] at v
  rw [gap,Nat.sub_eq_zero_of_le (show x≤y by omega),Nat.zero_add,Nat.mul_comm y x]
  omega

theorem variance (H : Uniform M n v F) (U : tally n f=u) :
    total M (fun a => gap (n*found n F f a) (u*v) * gap (n*found n F f a) (u*v)) ≤
      M * (n * (u*v)) := by
  let X := found n F f
  let c := u*v
  have y : total M (fun a => n*X a*(n*X a)) = M*(c*c) + n*total M (fun a => up u v (X a)) := by
    have e : (fun a => n*X a*(n*X a)) = (fun a => n*(n*(X a * X a))) := by
      funext a
      rw [Nat.mul_assoc,Nat.mul_left_comm (X a) n]
    rw [e,total_mul,total_mul,second H U,Nat.mul_add,Nat.mul_left_comm n (u*v),mean H U]
    rw [Nat.mul_left_comm (u*v) M]
  have r : total M (fun a => c*(n*X a)) = M*(c*c) := by
    rw [total_mul,total_mul,mean H U,Nat.mul_left_comm c M]
  have z := total_change M (fun a _ => square (n*X a) c)
  rw [total_add,total_add,total_add,y,total_const,r] at z
  have p := total_mono M (f:=fun a => up u v (X a)) (g:=fun _ => u*v) (by
    intro a _
    exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))
  rw [total_const] at p
  have q := Nat.mul_le_mul_left n p
  rw [Nat.mul_left_comm n M] at q
  change total M (fun a => gap (n*X a) c * gap (n*X a) c) ≤ _
  omega

theorem deviation (H : Uniform M n v F) (U : tally n f=u)
    {r : Nat} (pos : 0<r) (large : n*(u*v)≤r*r) :
    total M (fun a => gap (n*found n F f a) (u*v)) ≤ M*r := by
  let E := fun a => gap (n*found n F f a) (u*v)
  have p : total M (fun a => r*E a + r*E a) ≤ total M (fun a => E a * E a + r*r) := by
    apply total_mono
    intro a _
    have q := square (E a) r
    have t := Nat.zero_le (gap (E a) r * gap (E a) r)
    omega
  rw [total_add,total_add,total_const,total_mul] at p
  have v : total M (fun a => E a * E a) ≤ M*(r*r) :=
    Nat.le_trans (variance H U) (Nat.mul_le_mul_left M large)
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_left_comm r M]
  change r*total M (fun a => E a) ≤ _
  omega

#print axioms mean
#print axioms variance
#print axioms deviation
end SampleFlux
