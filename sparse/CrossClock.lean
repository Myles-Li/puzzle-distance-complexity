-- 所有目标共用同一个分期时钟。每个二进制尺度在每期只有一个连续窗口。
import sparse.CrossPass
namespace RatedLine.Cross
variable {h J q H D r p a i t : Nat}

def limit (h J : Nat) := J/(h+1)
def need (h q : Nat) := layers h * 2^q
def block (h J q : Nat) := min (need h q) (limit h J)
def offset (h J q : Nat) := J-(q+1)*block h J q
def width (h J q : Nat) :=
  if need h q ≤ limit h J then 1 else need h q / limit h J + 1
def baseOf (h J q p : Nat) := p/width h J q * width h J q

theorem need_pos (h q : Nat) : 0<need h q :=
  Nat.mul_pos (by unfold layers;omega) (Nat.pow_pos (by omega))

theorem limit_pos (large : h+1≤J) : 0<limit h J :=
  (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.one_mul];exact large)

theorem limit_bound (large : h+1≤J) :
    (h+1)*limit h J ≤ J ∧ J ≤ 2*((h+1)*limit h J) := by
  have lo := Nat.mul_div_le J (h+1)
  have rem := Nat.mod_lt J (show 0<h+1 by omega)
  have sum := Nat.mod_add_div J (h+1)
  have lower := Nat.le_mul_of_pos_right (h+1) (limit_pos large)
  unfold limit at *
  omega

theorem block_pos (large : h+1≤J) (q : Nat) : 0<block h J q := by
  have := need_pos h q
  have := limit_pos large
  unfold block;omega

theorem block_fits (large : h+1≤J) (q : Nat) : block h J q≤J := by
  have lo := (limit_bound large).1
  have low := Nat.le_mul_of_pos_left (limit h J) (show 0<h+1 by omega)
  unfold block;omega

theorem block_grows (h J : Nat) (le : i≤q) : block h J i≤block h J q := by
  have t : need h i≤need h q := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) le)
  unfold block;omega

theorem offset_eq (large : h+1≤J) (qh : q≤h) :
    offset h J q+(q+1)*block h J q=J := by
  have lo := Nat.mul_le_mul (Nat.succ_le_succ qh)
    (show block h J q ≤ limit h J by unfold block;omega)
  exact Nat.sub_add_cancel (Nat.le_trans lo (limit_bound large).1)

theorem offset_end (large : h+1≤J) (qh : q≤h) :
    offset h J q+block h J q≤J := by
  have k := offset_eq large qh
  rw [Nat.succ_mul] at k
  have nonneg := Nat.zero_le (q*block h J q)
  omega

theorem offset_order (large : h+1≤J) (iq : i<q) (qh : q≤h) :
    offset h J q+block h J q≤offset h J i := by
  have a := offset_eq large qh
  have b := offset_eq large (show i≤h by omega)
  have c : (i+1)*block h J i≤ q*block h J q := Nat.mul_le_mul iq (block_grows _ _ (by omega))
  rw [Nat.succ_mul] at a
  omega

theorem width_pos (h J q : Nat) : 0<width h J q := by
  unfold width;split <;> exact Nat.succ_pos _

theorem width_covers (large : h+1≤J) (q : Nat) :
    need h q≤width h J q *block h J q := by
  by_cases le : need h q≤limit h J
  · rw [width,if_pos le,block,Nat.min_eq_left le,Nat.one_mul]
    exact Nat.le_refl _
  rw [width,if_neg le,block,Nat.min_eq_right (by omega)]
  have low := Nat.mod_lt (need h q) (limit_pos large)
  have sum := Nat.mod_add_div (need h q) (limit h J)
  rw [Nat.succ_mul,Nat.mul_comm (need h q / limit h J)]
  omega

theorem slow (large : h+1≤J) (big : ¬need h q≤limit h J) :
    width h J q * J≤4*((h+1)*need h q) := by
  have t := Nat.div_mul_le_self (need h q) (limit h J)
  have x : width h J q*limit h J≤2*need h q := by
    rw [width,if_neg big,Nat.succ_mul];omega
  have r := Nat.mul_le_mul_left (width h J q) (limit_bound large).2
  rw [Nat.mul_left_comm _ 2,Nat.mul_left_comm (width h J q) (h+1)] at r
  have p := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (h+1) x)
  rw [Nat.mul_left_comm (h+1) 2] at p
  omega

-- 分期 p 处在该轮内的任一位置时，读出的轮次起点均为 a。
theorem base_eq (starts : ∃ t, a=t*width h J q) (low : a≤p) (high : p<a+width h J q) :
    baseOf h J q p=a := by
  obtain ⟨t,rfl⟩ := starts
  have pos := width_pos h J q
  have a := (Nat.le_div_iff_mul_le pos).mpr low
  have b := (Nat.div_lt_iff_lt_mul pos).mpr
    (show p<(t+1)*width h J q by rw [Nat.succ_mul];omega)
  rw [baseOf,show p/width h J q=t by omega]

#print axioms slow

def fresh (h q : Nat) := 8*((h+1)*need h q)

-- 每个期界，要么总历史够短，要么有一个近期登记且已完成的清理轮次。
theorem deadline (large : h+1≤J) (qh : q≤h) (p : Nat) :
    p*J≤fresh h q ∨
    ∃ a, (∃ t, a=t*width h J q) ∧ a+width h J q≤p ∧
      p*J≤a*J+offset h J q+fresh h q := by
  have nn := Nat.zero_le ((h+1)*need h q)
  by_cases small : need h q≤limit h J
  · have v : width h J q=1 := if_pos small
    cases p with
    | zero => left;rw [Nat.zero_mul];exact Nat.zero_le _
    | succ p =>
      right
      refine ⟨p,⟨p,by rw [v,Nat.mul_one]⟩,by omega,?_⟩
      have k := offset_eq large qh
      have b : (q+1)*block h J q≤(h+1)*need h q := Nat.mul_le_mul (Nat.succ_le_succ qh)
        (show block h J q ≤ need h q by unfold block;omega)
      rw [Nat.succ_mul,fresh]
      omega
  have slow' := slow large small
  have positive := width_pos h J q
  by_cases first : p<width h J q
  · left
    have z := Nat.mul_le_mul_right J (Nat.le_of_lt first)
    unfold fresh;omega
  right
  let t := p/width h J q-1
  have one := (Nat.le_div_iff_mul_le positive).mpr
    (show 1*width h J q≤p by rw [Nat.one_mul];omega)
  have qeq : p/width h J q=t+1 := by
    exact (Nat.sub_add_cancel one).symm
  have low := Nat.div_mul_le_self p (width h J q)
  have high := Nat.mod_lt p positive
  have sum := Nat.div_add_mod p (width h J q)
  rw [qeq,Nat.succ_mul] at low
  rw [Nat.mul_comm (width h J q),qeq,Nat.succ_mul] at sum
  refine ⟨t*width h J q,⟨t,rfl⟩,low,?_⟩
  have z := Nat.mul_le_mul_right J (show p≤t*width h J q+2*width h J q by omega)
  rw [Nat.add_mul,Nat.mul_assoc 2] at z
  unfold fresh;omega

#print axioms deadline
end RatedLine.Cross
