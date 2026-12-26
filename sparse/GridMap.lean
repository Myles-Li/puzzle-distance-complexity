-- 展平编号到格坐标。竖线压缩每箱穿过的两个交点。
import sparse.SharedGrid
namespace SharedGrid
open SlideCore SharedLine SharedLine.Spot SlideNet

variable {k i j a b x y : Nat}

def mark (r : Nat) := 4+4*(r%2)
def station (k r : Nat) := block k (r/2) (mark r)
def expand (i : Nat) := if i < 4 then i else if i < 7 then i+1 else i+2
def row (k z : Nat) := block k (z/(k-2)) (expand (z%(k-2)))
def horizontal (k i : Nat) : Cell :=
  (station k (lane (side k) i), offset (side k) i)
def vertical (k i : Nat) : Cell :=
  (row k (offset (thin k) i), station k (lane (thin k) i))

theorem mark_cases (a : Nat) : mark a = 4 ∨ mark a = 8 := by unfold mark; omega

theorem mark_lt (hk : 13 ≤ k) (a : Nat) : mark a < k := by
  have := mark_cases a; omega

theorem station_stripe (hk : 13 ≤ k) (a : Nat) : stripe k (station k a) := by
  rw [stripe,station,bmod (mark_lt hk a)]; exact mark_cases a

theorem station_bound (hk : 13 ≤ k) (ha : a < 2*k) : station k a < k*k :=
  bgrow (by omega : a/2 < k) (mark_lt hk a)

theorem station_inj (hk : 13 ≤ k) (e : station k a = station k b) : a = b := by
  have r := congrArg (fun x => x/k) e
  have s := congrArg (fun x => x%k) e
  simp only [station,bdiv (mark_lt hk _)] at r
  simp only [station,bmod (mark_lt hk _)] at s
  unfold mark at s
  omega

theorem expand_lt (hi : i < k-2) : expand i < k := by
  unfold expand; split <;> (try split) <;> omega

theorem expand_avoids (i : Nat) : expand i ≠ 4 ∧ expand i ≠ 8 := by
  unfold expand; split <;> (try split) <;> omega

theorem expand_inj (h : expand i = expand j) : i = j := by
  unfold expand at h
  repeat first | split at h | omega

theorem row_non (hk : 13 ≤ k) (a : Nat) : ¬ stripe k (row k a) := by
  have e := expand_lt (k:=k) (Nat.mod_lt a (by omega : 0 < k-2))
  rw [stripe,row,bmod e]
  have := expand_avoids (a%(k-2))
  omega

theorem row_bound (hk : 13 ≤ k) (ha : a < thin k) : row k a < k*k := by
  have hw : 0 < k-2 := by omega
  exact bgrow ((Nat.div_lt_iff_lt_mul hw).mpr ha) (expand_lt (k:=k) (Nat.mod_lt a hw))

theorem row_inj (hk : 13 ≤ k) (e : row k a = row k b) : a = b := by
  have r := congrArg (fun x => x/k) e
  have s := congrArg (fun x => x%k) e
  have f := fun t => expand_lt (k:=k) (Nat.mod_lt t (by omega : 0 < k-2))
  simp only [row,bdiv (f _)] at r
  simp only [row,bmod (f _)] at s
  have eq := expand_inj s
  exact (bmake a (k-2)).symm.trans (by rw [r,eq,bmake])

theorem h_inside (hk : 13 ≤ k) (hi : i ≤ hw k) : inside (k*k) (horizontal k i) :=
  ⟨station_bound hk (lane_lt (sides hk).1 (by omega) hi),offset_lt (sides hk).1 i⟩

theorem v_inside (hk : 13 ≤ k) (hi : i ≤ vw k) : inside (k*k) (vertical k i) :=
  ⟨row_bound hk (offset_lt (sides hk).2 i),
    station_bound hk (lane_lt (sides hk).2 (by omega) hi)⟩

theorem h_inj (hk : 13 ≤ k) (hi : 0 < i) (hj : 0 < j) (e : horizontal k i = horizontal k j) :
    i = j := by
  have r := station_inj hk (congrArg Prod.fst e)
  have s : offset (side k) i = offset (side k) j := congrArg Prod.snd e
  exact (code_offset (sides hk).1 hi).symm.trans (by rw [r,s,code_offset (sides hk).1 hj])

theorem v_inj (hk : 13 ≤ k) (hi : 0 < i) (hj : 0 < j) (e : vertical k i = vertical k j) :
    i = j := by
  have r := station_inj hk (congrArg Prod.snd e)
  have s := row_inj hk (congrArg Prod.fst e)
  exact (code_offset (sides hk).2 hi).symm.trans (by rw [r,s,code_offset (sides hk).2 hj])

theorem h_not_v (hk : 13 ≤ k) (i j : Nat) : horizontal k i ≠ vertical k j := by
  intro eq
  have h : stripe k (horizontal k i).1 := station_stripe hk _
  rw [eq] at h
  exact row_non hk _ h

theorem horizontal_code (a : Nat) (hx : x < side k) :
    horizontal k (code (side k) a x) = (station k a,x) := by
  rw [horizontal,lane_code a hx,offset_code a hx]

theorem vertical_code (a : Nat) (hx : x < thin k) :
    vertical k (code (thin k) a x) = (row k x,station k a) := by
  rw [vertical,lane_code a hx,offset_code a hx]

theorem row_pack (a : Nat) (hx : x < k-2) :
    row k (block (k-2) a x) = block k a (expand x) := by
  rw [row,bdiv hx,bmod hx]

theorem row_shift (hk : 13 ≤ k) (hx : x < thin k) : x ≤ row k x ∧ row k x ≤ x+2*k := by
  have hw : 0 < k-2 := by omega
  have a := (Nat.div_lt_iff_lt_mul hw).mpr hx
  have pos := Nat.zero_le (x/(k-2))
  have e := bmake x (k-2)
  have eq : x/(k-2) * k = x/(k-2) * (k-2) + x/(k-2)*2 := by
    rw [← Nat.mul_add,show k-2+2=k from by omega]
  unfold block at e
  unfold row block expand
  rw [eq]
  split <;> (try split) <;> omega

theorem row_unit (hk : 13 ≤ k) (a : Nat) (hx : x < k-2) :
    let z := block (k-2) a x
    row k (z+1) = row k z + 1 ∨
      (row k (z+1) = row k z + 2 ∧ x % (k-2) ∈ [3,6] ∧
       (row k z % k = 3 ∨ row k z % k = 7)) := by
  dsimp
  rw [row_pack a hx]
  by_cases remain : x+1 < k-2
  · rw [show block (k-2) a x + 1 = block (k-2) a (x+1) from by simp [block,Nat.add_assoc],
        row_pack a remain,bmod (expand_lt hx),Nat.mod_eq_of_lt hx]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    unfold block expand
    split <;> (try split) <;> (try split) <;> (try split) <;> omega
  left
  rw [show block (k-2) a x + 1 = block (k-2) (a+1) 0 from by
        rw [bstep]; unfold block; omega,
      row_pack (a+1) (show 0 < k-2 by omega)]
  unfold block
  rw [Nat.succ_mul]
  have t : 7 ≤ x := by omega
  rw [show expand 0 = 0 from rfl, show expand x = x+2 from by
       simp [expand, show ¬ x < 4 by omega, show ¬ x < 7 by omega]]
  omega

theorem row_step (hk : 13 ≤ k) (x : Nat) :
    row k (x+1) = row k x + 1 ∨
      (row k (x+1) = row k x + 2 ∧ (row k x % k = 3 ∨ row k x % k = 7)) := by
  have e := row_unit hk (x/(k-2)) (Nat.mod_lt x (show 0 < k-2 by omega))
  dsimp only at e
  rw [bmake] at e
  rcases e with step|⟨step,_,r⟩
  · exact Or.inl step
  · exact Or.inr ⟨step,r⟩

theorem offset_adj {W : Nat} (hp : 0 < W) (hi : 0 < i)
    (eq : lane W i = lane W (i+1)) :
    offset W i + 1 = offset W (i+1) ∨ offset W (i+1) + 1 = offset W i := by
  have u := within_lane _ _ eq hp hi (by omega)
  omega

theorem hadj (hk : 13 ≤ k) (hi : 0 < i)
    (eq : lane (side k) i = lane (side k) (i+1)) :
    dist (horizontal k (i+1)) (horizontal k i) = 1 := by
  have e := offset_adj (sides hk).1 hi eq
  simp only [dist,horizontal,eq]
  omega

-- 竖直展开后每步只多零或一格。附带精确识别两格跨越的上端局部坐标。
theorem vstep (hk : 13 ≤ k) (hi : 0 < i)
    (eq : lane (thin k) i = lane (thin k) (i+1)) :
    let x := offset (thin k) i
    let y := offset (thin k) (i+1)
    (x+1=y ∧ (row k y = row k x + 1 ∨
       (row k y = row k x + 2 ∧ (row k x % k = 3 ∨ row k x % k = 7)))) ∨
    (y+1=x ∧ (row k x = row k y + 1 ∨
       (row k x = row k y + 2 ∧ (row k y % k = 3 ∨ row k y % k = 7)))) := by
  dsimp
  rcases offset_adj (sides hk).2 hi eq with ea|eb
  · left; exact ⟨ea, by rw [← ea]; exact row_step hk _⟩
  · right; exact ⟨eb,by rw [← eb]; exact row_step hk _⟩

theorem vnear (hk : 13 ≤ k) (hi : 0 < i)
    (eq : lane (thin k) i = lane (thin k) (i+1)) :
    dist (vertical k (i+1)) (vertical k i) ≤ 2 := by
  have e := vstep hk hi eq
  dsimp only at e
  simp only [dist,vertical,eq]
  omega

end SharedGrid
