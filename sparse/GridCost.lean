-- 段内的距离和过线次数。长线的曼哈顿主项系数为一。
import sparse.GridEvent
namespace SharedGrid
open SlideCore SharedLine SlideNet
variable {k i j x y : Nat} {p q : Cell}

def extra (k i : Nat) := row k (offset (thin k) i) - offset (thin k) i
def meter (k i : Nat) := if lane (thin k) i % 2 = 0 then extra k i else 2*k-extra k i

theorem m_bound (hk : 13 ≤ k) (i : Nat) : meter k i ≤ 2*k := by
  have h := row_shift hk (offset_lt (sides hk).2 i)
  unfold meter extra
  split <;> omega

theorem offset_dir (hk : 13 ≤ k) (hi : 0 < i)
    (eq : lane (thin k) i = lane (thin k) (i+1)) :
    if lane (thin k) i % 2 = 0 then offset (thin k) i + 1 = offset (thin k) (i+1)
    else offset (thin k) (i+1) + 1 = offset (thin k) i := by
  have h := (sides hk).2
  have u := code_offset h hi
  have v := code_offset h (by omega : 0 < i+1)
  have a := offset_lt h i
  have b := offset_lt h (i+1)
  rw [← eq] at v
  unfold code block oriented at u v
  split <;> split at u <;> split at v <;> omega

theorem m_step (hk : 13 ≤ k) (hi : 0 < i) (li : x ≤ i)
    (eq : lane (thin k) i = lane (thin k) (i+1)) :
    meter k i + gapCross (vertical k) x i = meter k (i+1) := by
  have dir := offset_dir hk hi eq
  have step := vstep hk hi eq
  dsimp only at step
  have a := row_shift hk (offset_lt (sides hk).2 i)
  have b := row_shift hk (offset_lt (sides hk).2 (i+1))
  simp only [gapCross,if_neg (by omega : ¬i<x),dist,vertical,meter,←eq,extra]
  split at dir
  · rename_i e
    rw [if_pos e,if_pos e]
    rcases step with ⟨_,u|⟨u,_⟩⟩ | ⟨u,_⟩
    · split <;> omega
    · split <;> omega
    · omega
  · rename_i e
    rw [if_neg e,if_neg e]
    rcases step with ⟨u,_⟩|⟨_,u|⟨u,_⟩⟩
    · omega
    · split <;> omega
    · split <;> omega

theorem no_cross_yet (w : Wire) (a : Nat) : nCross w a a = 0 := by
  have h : total a (gapCross w a) ≤ total a (fun _ => 0) := by
    apply total_mono
    intro i hi; simp [gapCross,hi]
  rw [zero_total] at h
  unfold nCross;omega

theorem vertical_cross (hk : 13 ≤ k) (h : Span k (thin k) i j) :
    nCross (vertical k) i j ≤ 2*k := by
  have add : ∀ t, i ≤ t → t ≤ j →
      meter k i + nCross (vertical k) i t = meter k t := by
    intro t
    induction t with
    | zero =>
      have e := h.lo
      intro l _;omega
    | succ t ih =>
      intro l u
      by_cases e : i = t+1
      · rw [e,no_cross_yet,Nat.add_zero]
      have a := ih (by omega) (by omega)
      have p := h.lo
      have b := m_step hk (by omega : 0 < t) (by omega : i ≤ t)
        (h.succ (sides hk).2 (by omega) u)
      unfold nCross at *
      rw [total,← Nat.add_assoc,a,b]
  have a := add j h.order (by omega)
  have b := m_bound hk j
  omega

theorem horizontal_cross (hk : 13 ≤ k) (h : Span k (side k) i j) :
    nCross (horizontal k) i j ≤ 2*k := by
  refine Nat.le_trans (m := total j (fun _ => 0)) ?_ (by rw [zero_total];omega)
  apply total_mono
  intro r hr
  unfold gapCross
  split
  · omega
  rename_i l
  have := h.lo
  rw [if_pos (hadj hk (by omega) (h.succ (sides hk).1 (by omega) hr))]
  omega

def norm (i j : Nat) := i-j+(j-i)

theorem hmetric (hk : 13 ≤ k) (hi : 0 < i) (hj : 0 < j)
    (eq : lane (side k) i = lane (side k) j) :
    dist (horizontal k i) (horizontal k j) = norm i j := by
  have a := within_lane _ _ eq (sides hk).1 hi hj
  simp only [dist,horizontal,eq,norm]
  omega

theorem vmetric (hk : 13 ≤ k) (hi : 0 < i) (hj : 0 < j)
    (eq : lane (thin k) i = lane (thin k) j) :
    dist (vertical k i) (vertical k j) ≤ norm i j + 2*k ∧
      norm i j ≤ dist (vertical k i) (vertical k j) + 2*k := by
  have a := within_lane _ _ eq (sides hk).2 hi hj
  have l := row_shift hk (offset_lt (sides hk).2 i)
  have r := row_shift hk (offset_lt (sides hk).2 j)
  simp only [dist,vertical,eq,norm]
  omega

theorem dogleg (p q r : Cell) (e : p.1=q.1) (f : q.2=r.2) :
    dist p q + dist q r = dist p r := by unfold dist;omega

theorem event_length (hk : 13 ≤ k) (cp : Core k p) (cq : Core k q) :
    (vd k p q - vs k p q) + 1 + (hd k p q - hs k p q) ≤ dist p q + 7*k := by
  let a := horizontal k (hd k p q)
  let b := horizontal k (hs k p q)
  let c := vertical k (vs k p q)
  let d := vertical k (vd k p q)
  have e := hspan hk cp cq
  have f := vspan hk cp cq
  have r : a.1=b.1 := congrArg (station k) e.same.symm
  have t : b.2=d.2 := by
    change offset (side k) (hs k p q) = station k (lane (thin k) (vd k p q))
    rw [hs,vd,offset_code _ (h0b hk p cq),lane_code _ (v1b hk cq)]
    rfl
  have right := dogleg a b d r t
  have move : dist c b = 1 := turning hk cp cq
  have v := triangle c b d
  have u := triangle a p d
  have w := triangle p q d
  have first : dist a p ≤ 2*k := same_box_near hk (h_dest hk cp q)
  have last : dist q d ≤ 2*k := same_box_near hk (v_dest hk p cq).symm
  have row : dist a b = norm (hd k p q) (hs k p q) :=
    hmetric hk (Nat.lt_of_lt_of_le e.lo e.order) e.lo e.same.symm
  have col : norm (vs k p q) (vd k p q) ≤ dist c d + 2*k :=
    (vmetric hk f.lo (Nat.lt_of_lt_of_le f.lo f.order) f.same).2
  unfold norm at row col
  omega

end SharedGrid
