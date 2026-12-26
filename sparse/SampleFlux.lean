-- 无放回抽样。先证明按两格对调计数的严格恒等式，不用实数或概率公理。
import sparse.PipelineCost
namespace SampleFlux
open SharedLine (total total_mono total_add total_mul total_const total_change total_reverse
  zero_total transpose one_cell)
abbrev Bits := Nat → Bool
abbrev Pool := Nat → Bits

def bit (x : Bool) := if x then 1 else 0
def tally (n : Nat) (f : Bits) := total n (fun i => bit (f i))
def both (f g : Bits) : Bits := fun i => f i && g i
def miss (f g : Bits) : Bits := fun i => f i && !g i
def off (f g : Bits) : Bits := fun i => !f i && !g i
def hits (n : Nat) (f g : Bits) := tally n (both f g)
def trade (i j : Nat) (f : Bits) : Bits :=
  fun k => if k=i then f j else if k=j then f i else f k

-- 在整组取样上交换任意两个固定的抽样位，不改变有限和。
structure Uniform (M n v : Nat) (F : Pool) : Prop where
  count : ∀ a, a<M → tally n (F a)=v
  symm : ∀ i j, i<n → j<n → ∀ w : Bits → Nat,
      total M (fun a => w (F a)) = total M (fun a => w (trade i j (F a)))

variable {n M u v i j : Nat} {f g : Bits} {F : Pool}

theorem parts (n : Nat) (f g : Bits) :
    tally n f = hits n f g + tally n (miss f g) ∧
    tally n g = hits n f g + tally n (miss g f) ∧
    n = tally n f + tally n (miss g f) + tally n (off f g) := by
  unfold hits tally
  rw [←total_add,←total_add,←total_add,←total_add]
  refine ⟨total_change _ ?_,total_change _ ?_,?_⟩
  · intro i _;dsimp only [bit,both,miss];cases f i <;> cases g i <;> decide
  · intro i _;dsimp only [bit,both,miss];cases f i <;> cases g i <;> decide
  refine Eq.trans (show n=total n (fun _ => 1) by rw [total_const,Nat.mul_one]) (total_change _ ?_)
  intro i _;dsimp only [bit,miss,off];cases f i <;> cases g i <;> decide

theorem jump (hi : i<n) (mi : miss f g i=true) (mj : miss g f j=true) :
    hits n f (trade i j g)=hits n f g+1 := by
  have ht := one_cell n i
  rw [if_pos hi] at ht
  unfold hits tally
  rw [←ht,←total_add]
  simp [miss] at mi mj
  apply total_change
  intro k _
  by_cases a : k=i
  · subst k;simp [trade,bit,both,mi.1,mi.2,mj.1]
  by_cases b : k=j
  · subst k;simp [trade,bit,both,a,mj.2]
  simp [trade,bit,both,a,b]

def plus (f g : Bits) (i j : Nat) := bit (miss f g i) * bit (miss g f j)
def minus (f g : Bits) (i j : Nat) := bit (both f g i) * bit (off f g j)

theorem reverse (f g : Bits) (i j : Nat) : minus f (trade i j g) i j = plus f g i j := by
  by_cases eq : j=i
  · subst j
    simp only [plus,minus,both,off,miss,trade,if_true]
    cases f i <;> cases g i <;> decide
  simp only [plus,minus,both,off,miss,trade,if_true,if_neg eq]
  cases f i <;> cases f j <;> cases g i <;> cases g j <;> decide

theorem balance (hi : i<n) (hj : j<n) (H : Uniform M n v F)
    (f : Bits) (w : Nat → Nat) :
    total M (fun a => minus f (F a) i j * w (hits n f (F a))) =
    total M (fun a => plus f (F a) i j * w (hits n f (F a)+1)) := by
  refine Eq.trans (H.symm i j hi hj (fun g => minus f g i j * w (hits n f g))) ?_
  apply total_change
  intro a _
  rw [reverse]
  by_cases mi : miss f (F a) i=true
  · by_cases mj : miss (F a) f j=true
    · rw [jump hi mi mj]
    simp [plus,bit,mj]
  simp [plus,bit,mi]

theorem factor (n : Nat) (p q : Bits) (a : Nat) :
    total n (fun i => total n (fun j => bit (p i) * bit (q j) * a)) =
    tally n p * tally n q * a := by
  have row : ∀ i, total n (fun j => bit (p i) * bit (q j) * a) =
      (tally n q * a) * bit (p i) := by
    intro i
    rw [show (fun j => bit (p i) * bit (q j) * a) =
        (fun j => (a * bit (p i)) * bit (q j)) by
          funext j;rw [Nat.mul_comm _ a,Nat.mul_assoc],
      total_mul,Nat.mul_comm (a*_ ),←Nat.mul_assoc]
    rfl
  simp only [row,total_mul,tally]
  rw [Nat.mul_comm _ (total n (fun i => bit (p i))),Nat.mul_assoc]
end SampleFlux

namespace SampleFlux
open SharedLine (total total_mono total_add total_mul total_const total_change transpose)
variable {n M u v i j : Nat} {f g : Bits} {F : Pool}

theorem cycle (F : Nat → Nat → Nat → Nat) :
    total M (fun a => total n (fun i => total n (fun j => F a i j))) =
    total n (fun i => total n (fun j => total M (fun a => F a i j))) := by
  rw [transpose M n (fun a i => total n (F a i))]
  apply total_change
  intro i _
  rw [transpose M n (fun a j => F a i j)]

def down (n u v x : Nat) := x*(n-u-(v-x))
def up (u v x : Nat) := (u-x)*(v-x)

theorem flux (H : Uniform M n v F) (U : tally n f=u) (w : Nat → Nat) :
    total M (fun a => down n u v (hits n f (F a)) * w (hits n f (F a))) =
    total M (fun a => up u v (hits n f (F a)) * w (hits n f (F a)+1)) := by
  have tr :
      total M (fun a => total n (fun i => total n (fun j =>
        minus f (F a) i j * w (hits n f (F a))))) =
      total M (fun a => total n (fun i => total n (fun j =>
        plus f (F a) i j * w (hits n f (F a)+1)))) := by
    rw [cycle (M:=M) (n:=n) (fun a i j => minus f (F a) i j * w (hits n f (F a))),
        cycle (M:=M) (n:=n) (fun a i j => plus f (F a) i j * w (hits n f (F a)+1))]
    apply total_change;intro i hi
    apply total_change;intro j hj
    exact balance hi hj H _ _
  simp only [plus,minus,factor] at tr
  refine Eq.trans (total_change _ ?_) (Eq.trans tr (total_change _ ?_))
  · intro a ha
    have t := parts n f (F a)
    have v0 := H.count _ ha
    have e : n-u-(v-hits n f (F a))=tally n (off f (F a)) := by omega
    rw [down,e];rfl
  intro a ha
  have t := parts n f (F a)
  have v0 := H.count _ ha
  have e : u-hits n f (F a)=tally n (miss f (F a)) := by omega
  have k : v-hits n f (F a)=tally n (miss (F a) f) := by omega
  rw [up,e,k]

theorem linear {x : Nat} (xu : x≤u) (xv : x≤v) (sum : u+(v-x)≤n) :
    down n u v x + u*v = up u v x + n*x := by
  have a : n=(n-u-(v-x))+u+(v-x) := by omega
  have b : u=(u-x)+x := by omega
  have c : v=(v-x)+x := by omega
  have p := congrArg (fun m => m*x) a
  have q := congrArg (fun m => u*m) c
  have r := congrArg (fun m => m*(v-x)) b
  simp only [Nat.add_mul,Nat.mul_add] at p q r
  unfold down up
  rw [Nat.mul_comm x _,Nat.mul_comm (v-x) x] at *
  omega

#print axioms flux
end SampleFlux
