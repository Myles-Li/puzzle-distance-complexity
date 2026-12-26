-- 具体几何。左上 k² × k² 子盘分作 k × k 箱，每箱边长 k。
import sparse.PipelineCost
namespace SharedGrid
open SlideCore SharedLine SharedLine.Spot SlideNet

def Core (k : Nat) (p : Cell) : Prop :=
  p.1 < k*k ∧ p.2 < k*k ∧ 11 ≤ p.1 % k ∧ 11 ≤ p.2 % k

def box (k : Nat) (p : Cell) : Cell := (p.1/k,p.2/k)
def stripe (k x : Nat) : Prop := x%k=4 ∨ x%k=8
def Safe (k : Nat) (p : Cell) : Prop := Core k p ∨ stripe k p.1 ∨ stripe k p.2
def block (k a x : Nat) := a*k+x
def angle (k : Nat) : Cell := (k*k-1,k*k-1)
def side (k : Nat) := k*k
def thin (k : Nat) := k*(k-2)
def hw (k : Nat) := (2*k)*side k
def vw (k : Nat) := (2*k)*thin k

variable {n k a b i j x y W : Nat} {p q : Cell}

theorem bdiv (h : x < k) (a : Nat) : block k a x / k = a := by
  unfold block
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [Nat.succ_mul]; omega

theorem bmod (h : x < k) (a : Nat) : block k a x % k = x := by
  unfold block
  rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h]

theorem bmake (x k : Nat) : block k (x/k) (x%k) = x := by
  unfold block
  rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]

theorem bgrow (ab : a < b) (hx : x < k) : block k a x < b*k := by
  have h := Nat.mul_le_mul_right k (show a+1 ≤ b from ab)
  rw [Nat.succ_mul] at h
  unfold block
  omega

theorem bsep (ab : a < b) (hx : x < k) (y : Nat) :
    block k a x < block k b y := Nat.lt_of_lt_of_le (bgrow ab hx) (Nat.le_add_right _ _)

theorem bstep (a k : Nat) : block k (a+1) 0 = block k a k := by
  simp [block,Nat.succ_mul]

theorem axis (h : x < k*k) (hk : 13 ≤ k) : x/k < k :=
  (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mpr h

theorem sides (hk : 13 ≤ k) : 0 < side k ∧ 0 < thin k := by
  unfold side thin
  exact ⟨Nat.mul_pos (by omega) (by omega),Nat.mul_pos (by omega) (by omega)⟩

theorem Core.valid (h : Core k p) (hn : k*k ≤ n) : inside n p :=
  ⟨Nat.lt_of_lt_of_le h.1 hn,Nat.lt_of_lt_of_le h.2.1 hn⟩

theorem Core.boxed (h : Core k p) (hk : 13 ≤ k) : inside k (box k p) :=
  ⟨axis h.1 hk,axis h.2.1 hk⟩

theorem Core.safe (h : Core k p) : Safe k p := Or.inl h

theorem Core.not_row (h : Core k p) : ¬ stripe k p.1 := by
  have := h.2.2.1; unfold stripe; omega

theorem Core.not_col (h : Core k p) : ¬ stripe k p.2 := by
  have := h.2.2.2; unfold stripe; omega

theorem corner_core (hk : 13 ≤ k) : Core k (angle k) := by
  have pos := (sides hk).1
  unfold side at pos
  have eq : k*k-1=block k (k-1) (k-1) := by
    have e := Nat.succ_mul (k-1) k
    rw [show (k-1).succ=k from by omega] at e
    unfold block
    omega
  have r : (k*k-1)%k = k-1 := by rw [eq,bmod (by omega)]
  unfold Core angle
  dsimp
  omega

-- 线内坐标从零计，合并后的全局线格编号从一开始。
def oriented (W r x : Nat) := if r%2 = 0 then x else W-1-x
def code (W r x : Nat) := block W r (oriented W r x) + 1
def lane (W i : Nat) := (i-1)/W
def offset (W i : Nat) := oriented W (lane W i) ((i-1)%W)

theorem orient_bound (r : Nat) (h : x < W) : oriented W r x < W := by
  unfold oriented; split <;> omega

theorem reflect (r : Nat) (h : x < W) : oriented W r (oriented W r x) = x := by
  unfold oriented; split <;> omega

theorem lane_code (r : Nat) (h : x < W) : lane W (code W r x) = r := by
  simp [lane,code,bdiv (orient_bound r h)]

theorem offset_code (r : Nat) (h : x < W) : offset W (code W r x) = x := by
  rw [offset,lane_code r h]
  simp [code,bmod (orient_bound r h),reflect r h]

theorem code_offset (hw : 0 < W) (hi : 0 < i) :
    code W (lane W i) (offset W i) = i := by
  rw [code,offset,reflect _ (Nat.mod_lt _ hw),lane,bmake]
  omega

theorem offset_lt (hw : 0 < W) (i : Nat) : offset W i < W :=
  orient_bound _ (Nat.mod_lt _ hw)

theorem code_bounds (r : Nat) (hx : x < W) :
    r*W < code W r x ∧ code W r x ≤ (r+1)*W := by
  have h := orient_bound r hx
  unfold code block
  rw [Nat.succ_mul]; omega

theorem code_ok (r : Nat) (hr : r < 2*k) (hx : x < W) :
    0 < code W r x ∧ code W r x ≤ (2*k)*W := by
  have b := code_bounds r hx
  exact ⟨Nat.zero_lt_succ _,Nat.le_trans b.2 (Nat.mul_le_mul_right W hr)⟩

theorem lane_lt (hw : 0 < W) (hk : 0 < k) (hi : i ≤ (2*k)*W) : lane W i < 2*k := by
  have pos := Nat.mul_pos (show 0 < 2*k by omega) hw
  exact (Nat.div_lt_iff_lt_mul hw).mpr (by omega : i-1 < 2*k*W)

theorem lane_of_between (u : Nat) (hx : x < W) (hy : y < W)
    (lo : code W u x ≤ i) (hi : i ≤ code W u y) : lane W i = u := by
  have left := (code_bounds u hx).1
  have pi : 0 < code W u x := Nat.zero_lt_succ _
  have right := (code_bounds u hy).2
  exact Nat.div_eq_of_lt_le (by omega : u*W ≤ i-1) (by omega : i-1 < (u+1)*W)

theorem within_lane (x y : Nat) (h : lane W x = lane W y) (p : 0 < W)
    (xx : 0 < x) (yy : 0 < y) :
    (offset W x + (y-x) = offset W y + (x-y)) ∨
    (offset W y + (y-x) = offset W x + (x-y)) := by
  have a := code_offset p xx
  have b := code_offset p yy
  rw [h] at a
  have c := offset_lt p x
  have d := offset_lt p y
  unfold code block oriented at a b
  split at a <;> split at b <;> omega


structure Visits (k N : Nat) (path : Nat → Cell) : Prop where
  core : ∀ t, t ≤ N → Core k (path t)
  distinct : ∀ i j, i ≤ N → j ≤ N → path i = path j → i = j

structure Homes (n k N : Nat) (blank : Cell) (f : Nat → Cell) : Prop where
  inside : ∀ t, t < N → SlideCore.inside n (f t)
  safe : ∀ t, t < N → Safe k (f t)
  full : ∀ t, t < N → f t ≠ blank
  distinct : ∀ i j, i < N → j < N → f i = f j → i = j

def Delivery (C : Nat) : Prop :=
  ∀ {n k N : Nat} {path : Nat → Cell}, 13 ≤ k → k*k ≤ n → N ≤ n*n → Visits k N path →
    ∃ pre post : Nat → Cell, Homes n k N (path 0) pre ∧ Homes n k N (path N) post ∧
      total N (fun j => dist (pre j) (path (j+1))) ≤ C*(n*n*k) ∧
      total N (fun j => dist (post j) (path j)) ≤ C*(n*n*k) ∧
      ∀ B : Board, ∃ D, Run n B D (path 0) (path N)
        (total N (fun j => dist (path (j+1)) (path j)) + C*(n*n*k)) ∧
        ∀ j, j < N → D (post j) = B (pre j)

end SharedGrid
