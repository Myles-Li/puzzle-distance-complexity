-- 单次事件的源格 p、目的槽 q。横线以反向时间计，竖线按正向。
import sparse.CrossAux
namespace SharedGrid
open SlideCore SharedLine SlideNet

variable {n k W i j r x y : Nat} {p q : Cell}

def east (k : Nat) (p q : Cell) := if p.2/k < q.2/k then 1 else 0
def north (k : Nat) (p q : Cell) := if q.1/k < p.1/k then 1 else 0
def hr (k : Nat) (p q : Cell) := 2*(p.1/k) + east k p q
def vc (k : Nat) (p q : Cell) := 2*(q.2/k) + north k p q
def h0 (k : Nat) (p q : Cell) := station k (vc k p q)
def h1 (k : Nat) (p : Cell) := block k (p.2/k) 10
def v0 (k : Nat) (p q : Cell) := block (k-2) (p.1/k) (4+3*east k p q - north k p q)
def v1 (k : Nat) (q : Cell) := block (k-2) (q.1/k) 8
def hs (k : Nat) (p q : Cell) := code (side k) (hr k p q) (h0 k p q)
def hd (k : Nat) (p q : Cell) := code (side k) (hr k p q) (h1 k p)
def vs (k : Nat) (p q : Cell) := code (thin k) (vc k p q) (v0 k p q)
def vd (k : Nat) (p q : Cell) := code (thin k) (vc k p q) (v1 k q)

structure Span (k W i j : Nat) : Prop where
  lo : 0 < i
  order : i ≤ j
  hi : j ≤ (2*k)*W
  same : lane W i = lane W j

theorem span_codes (r : Nat) (hr : r < 2*k) (hx : x < W) (hy : y < W)
    (order : oriented W r x ≤ oriented W r y) :
    Span k W (code W r x) (code W r y) :=
  ⟨(code_ok r hr hx).1, by unfold code block; omega, (code_ok r hr hy).2,
    (lane_code r hx).trans (lane_code r hy).symm⟩

theorem Span.bounds (h : Span k W i j) (p : 0 < W) :
    lane W i * W < i ∧ j ≤ (lane W i + 1)*W := by
  have a := code_bounds (lane W i) (offset_lt p i)
  have q : 0 < j := Nat.lt_of_lt_of_le h.lo h.order
  have b := code_bounds (lane W j) (offset_lt p j)
  rw [code_offset p h.lo] at a
  rw [code_offset p q,← h.same] at b
  exact ⟨a.1,b.2⟩

theorem Span.ident (h : Span k W i j) (p : 0 < W) (l : i ≤ x) (r : x ≤ j) :
    lane W x = lane W i := by
  obtain ⟨a,b⟩ := h.bounds p
  have := h.lo
  exact Nat.div_eq_of_lt_le (by omega : lane W i * W ≤ x-1)
    (by omega : x-1 < (lane W i+1)*W)

theorem Span.succ (h : Span k W i j) (p : 0 < W) (l : i ≤ x) (r : x < j) :
    lane W x = lane W (x+1) :=
  (h.ident p l (by omega)).trans (h.ident p (by omega) r).symm

theorem ed (k : Nat) (p q : Cell) : east k p q ≤ 1 := by unfold east;split <;> omega
theorem nd (k : Nat) (p q : Cell) : north k p q ≤ 1 := by unfold north;split <;> omega

theorem hr_div (k : Nat) (p q : Cell) : hr k p q / 2 = p.1/k := by
  have := ed k p q; unfold hr;omega

theorem vc_div (k : Nat) (p q : Cell) : vc k p q / 2 = q.2/k := by
  have := nd k p q; unfold vc;omega

theorem hr_mod (k : Nat) (p q : Cell) : hr k p q % 2 = east k p q := by
  have := ed k p q; unfold hr;omega

theorem vc_mod (k : Nat) (p q : Cell) : vc k p q % 2 = north k p q := by
  have := nd k p q; unfold vc;omega

theorem hr_bound (hk : 13 ≤ k) (cp : Core k p) (q : Cell) : hr k p q < 2*k := by
  have := hr_div k p q;have := axis cp.1 hk;omega

theorem vc_bound (hk : 13 ≤ k) (p : Cell) (cq : Core k q) : vc k p q < 2*k := by
  have := vc_div k p q;have := axis cq.2.1 hk;omega

theorem v0_local (hk : 13 ≤ k) (p q : Cell) : 4+3*east k p q - north k p q < k-2 := by
  have := ed k p q;omega

theorem h0b (hk : 13 ≤ k) (p : Cell) (cq : Core k q) : h0 k p q < side k :=
  station_bound hk (vc_bound hk p cq)

theorem h1b (hk : 13 ≤ k) (cp : Core k p) : h1 k p < side k :=
  bgrow (axis cp.2.1 hk) (show 10 < k by omega)

theorem v0b (hk : 13 ≤ k) (cp : Core k p) (q : Cell) : v0 k p q < thin k :=
  bgrow (axis cp.1 hk) (v0_local hk p q)

theorem v1b (hk : 13 ≤ k) (cq : Core k q) : v1 k q < thin k :=
  bgrow (axis cq.1 hk) (show 8 < k-2 by omega)

theorem hspan (hk : 13 ≤ k) (cp : Core k p) (cq : Core k q) :
    Span k (side k) (hs k p q) (hd k p q) := by
  apply span_codes _ (hr_bound hk cp q) (h0b hk p cq) (h1b hk cp)
  rw [oriented,oriented,hr_mod]
  unfold h0 station h1
  rw [vc_div]
  by_cases e : p.2/k < q.2/k
  · have ne : east k p q ≠ 0 := by simp [east,e]
    rw [if_neg ne,if_neg ne]
    have lt := bsep e (by omega : 10 < k) (mark (vc k p q))
    omega
  have ne : east k p q = 0 := by simp [east,e]
  rw [if_pos ne,if_pos ne]
  by_cases eq : p.2/k = q.2/k
  · rw [eq]
    have h := mark_cases (vc k p q)
    unfold block;omega
  exact Nat.le_of_lt (bsep (by omega : q.2/k < p.2/k) (mark_lt hk _) 10)

theorem vspan (hk : 13 ≤ k) (cp : Core k p) (cq : Core k q) :
    Span k (thin k) (vs k p q) (vd k p q) := by
  apply span_codes _ (vc_bound hk p cq) (v0b hk cp q) (v1b hk cq)
  rw [oriented,oriented,vc_mod]
  unfold v0 v1
  by_cases e : q.1/k < p.1/k
  · have ne : north k p q ≠ 0 := by simp [north,e]
    rw [if_neg ne,if_neg ne]
    have lt := bsep e (by omega : 8 < k-2) (4+3*east k p q - north k p q)
    omega
  have ne : north k p q = 0 := by simp [north,e]
  rw [if_pos ne,if_pos ne]
  by_cases eq : p.1/k = q.1/k
  · rw [eq]
    have h := ed k p q
    unfold block;omega
  exact Nat.le_of_lt (bsep (by omega : p.1/k < q.1/k) (v0_local hk p q) 8)

theorem h_dest (hk : 13 ≤ k) (cp : Core k p) (q : Cell) :
    box k (horizontal k (hd k p q)) = box k p := by
  rw [hd,horizontal_code _ (h1b hk cp)]
  simp only [box,station,h1,bdiv (mark_lt hk _),bdiv (show 10 < k by omega),hr_div]

theorem v_dest (hk : 13 ≤ k) (p : Cell) (cq : Core k q) :
    box k (vertical k (vd k p q)) = box k q := by
  rw [vd,vertical_code _ (v1b hk cq)]
  simp only [box,station,v1,row_pack _ (show 8 < k-2 by omega),
    show expand 8 = 10 from rfl,bdiv (mark_lt hk _),bdiv (show 10 < k by omega),vc_div]

theorem turning (hk : 13 ≤ k) (cp : Core k p) (cq : Core k q) :
    dist (vertical k (vs k p q)) (horizontal k (hs k p q)) = 1 := by
  rw [vs,hs,vertical_code _ (v0b hk cp q),horizontal_code _ (h0b hk p cq)]
  simp only [h0,v0,row_pack _ (v0_local hk p q),dist,station,mark,hr_div,hr_mod]
  have ha := ed k p q
  have hb := nd k p q
  unfold block expand
  split <;> (try split) <;> omega

end SharedGrid
