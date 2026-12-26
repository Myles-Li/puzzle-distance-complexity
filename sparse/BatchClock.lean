-- 按可容纳的最末若干完整批次保留清理窗口，期限在箱段层面确定。
import sparse.RatedChain
namespace RatedLine
open SharedLine (total total_const total_mono total_change total_mul)
variable {p k J H h D d i : Nat}

def tail (h p : Nat) := rounds h*(2^p-1)
theorem tail_zero (h : Nat) : tail h 0=0 := by simp [tail]
theorem tail_step (h p : Nat) : tail h (p+1)=tail h p+rounds h * 2^p := by
  have z : 0<2^p := Nat.pow_pos (by omega)
  rw [tail,tail,←Nat.mul_add,Nat.pow_succ,show 2^p*2-1=2^p-1+2^p by omega]

theorem tail_le (a : Nat) (hi : a≤p) : tail h a≤tail h p := by
  unfold tail
  exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) hi) 1)

theorem room_exists (h : Nat) (J : Nat) (bound : J≤2^h) (pos : 0<J) :
    ∃ p≤h, tail h p≤J ∧ J<tail h (p+1) := by
  have big : J<tail h (h+1) := by
    have z := Nat.mul_le_mul_right (2^(h+1)-1) (show 2≤rounds h by unfold rounds;omega)
    unfold tail
    rw [Nat.pow_succ] at z ⊢
    omega
  obtain ⟨i,z,min⟩ := Freight.minimum id (show ∃ i, J<tail h i from ⟨_,big⟩)
  cases i with
  | zero => rw [tail_zero] at z;omega
  | succ p =>
    have i : p+1≤h+1 := min _ big
    refine ⟨p,by omega,?_,z⟩
    by_cases bad : J<tail h p
    · have e : p+1≤p := min _ bad;omega
    omega

def chargeLimit (h H : Nat) := rounds h*(4*H)

theorem ceiling (h H D p : Nat) (dh : D≤H) (prior : ∀ q, q<p → D*2^q<H) :
    D*tail h (p+1) ≤ chargeLimit h H := by
  unfold tail chargeLimit
  rw [Nat.mul_left_comm D (rounds h)]
  apply Nat.mul_le_mul_left
  cases p with
  | zero => simp;omega
  | succ p =>
    have q := prior p (by omega)
    have z := Nat.mul_le_mul_left D (Nat.sub_le (2^(p+1+1)) 1)
    rw [Nat.pow_succ (m:=p+1),Nat.pow_succ,←Nat.mul_assoc,←Nat.mul_assoc] at z
    rw [Nat.pow_succ,Nat.pow_succ]
    omega

def Deadline (h H D J p d : Nat) :=
  d≤J ∧ D*d ≤ chargeLimit h H ∧
  (d=J ∨ ∃ q, q<p ∧ d=tail h (q+1) ∧ H≤D*2^q)

theorem deadline_exists (dh : D≤H) (room : tail h p≤J) (last : J<tail h (p+1)) :
    ∃ d, Deadline h H D J p d := by
  by_cases full : ∃ q, q<p ∧ H≤D*2^q
  · obtain ⟨q,⟨qp,hq⟩,first⟩ := Freight.minimum id full
    have prior : ∀ u, u<q → D*2^u<H := by
      intro u uq
      by_cases low : D*2^u<H
      · exact low
      have a : q≤u := first _ ⟨by omega,by omega⟩
      omega
    exact ⟨_,Nat.le_trans (tail_le (q+1) qp) room,ceiling h H D q dh prior,Or.inr ⟨q,qp,rfl,hq⟩⟩
  have prior : ∀ q, q<p → D*2^q<H := by
    intro q qp
    exact Nat.lt_of_not_ge (fun e => full ⟨q,qp,e⟩)
  exact ⟨J,Nat.le_refl _,Nat.le_trans (Nat.mul_le_mul_left D (Nat.le_of_lt last))
    (ceiling h H D p dh prior),Or.inl rfl⟩

theorem harmonic (h cap : Nat) (f : Nat → Nat) (each : ∀ i, (i+1)*f i≤cap) :
    total (2^h) f ≤ (h+1)*cap := by
  induction h with
  | zero =>
    have p := each 0
    simpa [total] using p
  | succ h ih =>
    rw [Nat.pow_succ,Nat.mul_two,prefix_total,Nat.succ_mul (h+1)]
    apply Nat.add_le_add ih
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (show 0<2 by omega) (n:=h))
    rw [←total_mul,←total_const (2^h) cap]
    apply total_mono
    intro i _
    exact Nat.le_trans (Nat.mul_le_mul_right _ (show 2^h≤2^h+i+1 by omega)) (each _)

#print axioms room_exists
#print axioms deadline_exists
#print axioms harmonic
end RatedLine

namespace RatedLine
open SharedLine (total total_const total_mono total_change total_mul total_reverse total_shift total_add one_cell)
variable {p k J H h D d i : Nat}

theorem harmonic_left (f : Nat → Nat) (kh : k≤2^h) (cap : Nat) (each : ∀ i, i<k → i*f i≤cap)
    (head : f 0≤J) :
    total k f ≤ J + (h+1)*cap := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ k =>
    rw [total_shift]
    apply Nat.add_le_add head
    let g := fun i => if i<k then f (i+1) else 0
    have eq : total k (fun i => f (i+1))=total k g := by
      apply total_change
      intro i hi
      simp [g,hi]
    rw [eq]
    refine Nat.le_trans (prefix_le g (show k≤2^h by omega)) (harmonic h cap g ?_)
    intro i
    by_cases e : i<k
    · simpa [g,e] using each (i+1) (by omega)
    simp [g,e]

def stockTime (h H J : Nat) := 2*J+(h+1)*chargeLimit h H

structure DueTable (k h H J p : Nat) where
  left : Nat → Nat
  start : left 0=J
  limited : ∀ i, i<k → left i≤J
  chosen : ∀ i, i<k → left i<J →
    ∃ q, q<p ∧ left i=tail h (q+1) ∧ H≤(k-(i+1))*2^q
  totalFee : total k left ≤ stockTime h H J

theorem dueTable (kh : k≤2^h) (kh' : k≤H) (room : tail h p≤J) (last : J<tail h (p+1)) :
    Nonempty (DueTable k h H J p) := by
  have all (i : Nat) := deadline_exists (D:=k-(i+1)) (H:=H) (by omega) room last
  let f := fun i => (all i).choose
  have full (i) : Deadline h H (k-(i+1)) J p (f i) := (all i).choose_spec
  let g := fun j => f (k-1-j)
  have good : ∀ j, j<k → j*g j ≤ chargeLimit h H := by
    intro j hj
    have z := (full (k-1-j)).2.1
    rw [show k-(k-1-j+1)=j by omega] at z
    exact z
  have sum := harmonic_left g kh _ good (full (k-1-0)).1
  have a : total k f ≤ J + (h+1)*chargeLimit h H := by
    rw [←total_reverse]
    exact sum
  let v := fun i => if i=0 then J else f i
  refine ⟨v,if_pos rfl,?_,?_,?_⟩
  · intro i _
    dsimp only [v];split
    · omega
    exact (full i).1
  · intro i _ lt
    by_cases e : i=0
    · subst i;simp [v] at lt
    simp only [v,if_neg e] at lt ⊢
    exact (full i).2.2.resolve_left (by omega)
  have x : total k v ≤ total k (fun i => f i + J*(if i=0 then 1 else 0)) := by
    apply total_mono
    intro i _;dsimp only [v];split <;> simp <;> omega
  rw [total_add,total_mul,one_cell] at x
  change total k (fun i => f i) ≤ _ at a
  unfold stockTime
  split at x <;> simp only [Nat.mul_one,Nat.mul_zero] at x <;>omega

#print axioms dueTable
end RatedLine
