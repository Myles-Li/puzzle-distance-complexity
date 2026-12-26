-- 在多个重叠区间上用一张等级表同时满足所有已登记目标的优先权。
import sparse.TimedDrain
namespace TimedDrain
open SharedLine
abbrev Table := Nat → List Nat

def points (e : Nat) : List Nat → Nat
  | [] => 0
  | z :: rest => (if z ≤ e then 1 else 0) + points e rest

def grade (d : Dest) (tags : Table) (lo hi x j : Nat) :=
  if x < d j then
    if lo ≤ j ∧ j < hi then 2+points (d j) (tags x) else 1
  else 0

theorem points_le (e : Nat) (u : List Nat) : points e u ≤ u.length := by
  induction u with
  | nil => simp [points]
  | cons z u ih =>
    rw [points,List.length_cons]
    split <;> omega

theorem points_mono {p q : Nat} (pq : p ≤ q) (u : List Nat) :
    points p u ≤ points q u := by
  induction u with
  | nil => exact Nat.le_refl _
  | cons z u ih =>
    rw [points,points]
    split <;> split <;> omega

theorem points_lt {p q b : Nat} {u : List Nat} (pb : p < b) (bq : b ≤ q) (mem : b ∈ u) :
    points p u < points q u := by
  induction u with
  | nil => contradiction
  | cons z u ih =>
    rw [points,points]
    rcases List.mem_cons.mp mem with eq|tail
    · have := points_mono (Nat.le_of_lt (Nat.lt_of_lt_of_le pb bq)) u
      split <;> split <;> omega
    · have := ih tail
      split <;> split <;> omega

variable {N L lo hi a b s r t x j q : Nat} {d : Dest} {z : Pos} {tags : Table}

theorem graded (jm : marked d lo hi b j) (xb : x < b) (mem : b ∈ tags x)
    (sel : grade d tags lo hi x j ≤ grade d tags lo hi x q) :
    marked d lo hi b q := by
  unfold marked at jm ⊢
  have jf : x < d j := by omega
  unfold grade at sel
  rw [if_pos jf,if_pos (And.intro jm.1 jm.2.1)] at sel
  split at sel
  · split at sel
    · by_cases h : d q < b
      · have := points_lt h jm.2.2 mem
        omega
      · omega
    · omega
  · omega

-- 任意事件在有待送的过境牌时送出一张等级最高的牌。
def Highest (d : Dest) (z : Pos) (tags : Table) (lo hi s r : Nat) :=
  ∀ t, s ≤ t → t < s+r → ∀ x, z (t+1) t ≤ x → x < d t →
  ∀ j, j < t → z t j = x → x < d j →
    ∃ q, q < t ∧ z t q = x ∧ x < z (t+1) q ∧
          grade d tags lo hi x j ≤ grade d tags lo hi x q

theorem priority_of_highest (hs : hi ≤ s) (h : Highest d z tags lo hi s r)
    (mem : ∀ x, a ≤ x → x < b → b ∈ tags x) :
    Priority d z lo hi a b s r := by
  intro t st tr cov i ai ib e
  obtain ⟨j,jm,zj⟩ := e
  have ss : z (t+1) t ≤ a ∧ b ≤ d t := by
    unfold through at cov
    by_cases w : z (t+1) t ≤ a ∧ b ≤ d t
    · exact w
    · rw [if_neg w] at cov;contradiction
  have jm' := jm
  unfold marked at jm'
  obtain ⟨q,_,zq,move,rank⟩ := h t st tr i (by omega) (by omega) j (by omega) zj (by omega)
  exact ⟨q,graded jm ib (mem i ai ib) rank,zq,move⟩

theorem clear_highest (st : Step N L d z) (ha : 1 ≤ a) (ab : a ≤ b) (hb : b ≤ L)
    (hs : hi ≤ s) (hn : s+r ≤ N)
    (initial : ∀ j, marked d lo hi b j → a ≤ z s j)
    (h : Highest d z tags lo hi s r)
    (mem : ∀ x, a ≤ x → x < b → b ∈ tags x)
    (supply : 2*b ≤ hits d z a b s r) :
    ∀ j, marked d lo hi b j → b ≤ z (s+r) j :=
  clear st ha ab hb hs hn initial (priority_of_highest hs h mem) supply

-- 一个存量槽在固定登记期内，每次交换后等级下降。换出总数不超过等级上限。
theorem slot_fee (stock : Nat → Nat) (x n : Nat)
    (rule : ∀ i, i < n → stock (i+1) = stock i ∨
      grade d tags lo hi x (stock (i+1)) < grade d tags lo hi x (stock i)) :
    total n (fun i => if stock (i+1)=stock i then 0 else 1) ≤ 2+(tags x).length := by
  have pay : ∀ t, t ≤ n →
      total t (fun i => if stock (i+1)=stock i then 0 else 1) +
        grade d tags lo hi x (stock t) ≤ grade d tags lo hi x (stock 0) := by
    intro t
    induction t with
    | zero => intro _;simp [total]
    | succ t ih =>
      intro ht
      have prev := ih (by omega)
      rw [total]
      rcases rule t ht with e|e
      · rw [if_pos e,e];omega
      · rw [if_neg (by intro eq;rw [eq] at e;omega : ¬stock (t+1)=stock t)]
        omega
  have p := pay n (Nat.le_refl _)
  have ub : grade d tags lo hi x (stock 0) ≤ 2+(tags x).length := by
    have bnd := points_le (d (stock 0)) (tags x)
    unfold grade
    split
    · split <;> omega
    · omega
  omega

#print axioms clear_highest
#print axioms slot_fee
end TimedDrain
