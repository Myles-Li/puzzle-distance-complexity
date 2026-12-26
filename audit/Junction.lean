-- SPDX-License-Identifier: MIT
-- 交会区外格的几何收费。只依赖 Lean 4.8.0 核心库。
import Init

namespace Junction

abbrev Cell := Int × Int

def Adj (p q : Cell) : Prop :=
  (p.1 = q.1 ∧ (p.2+1 = q.2 ∨ p.2 = q.2+1)) ∨
  (p.2 = q.2 ∧ (p.1+1 = q.1 ∨ p.1 = q.1+1))

theorem Adj.symm {p q : Cell} (h : Adj p q) : Adj q p := by
  unfold Adj at *
  omega

-- 有限非空格集的共边连通性，用任意闭合集是否覆盖全体来表达。
-- 列表顺序任意，允许重复只会使下界变弱。实际应用中逐格列一次。
def Connected (s : List Cell) : Prop :=
  (∃ p, p ∈ s) ∧
  ∀ F : Cell → Prop, (∃ p, p ∈ s ∧ F p) →
    (∀ p, p ∈ s → F p → ∀ q, q ∈ s → Adj p q → F q) →
    ∀ q, q ∈ s → F q

theorem Connected.add {s : List Cell} {p q : Cell} (h : Connected s)
    (hp : p ∈ s) (a : Adj p q) : Connected (q :: s) := by
  refine ⟨⟨q, by simp⟩, ?_⟩
  intro F start closed
  have init : ∃ x, x ∈ s ∧ F x := by
    obtain ⟨x,hx,fx⟩ := start
    rcases List.mem_cons.mp hx with hq | hi
    · subst x
      exact ⟨p,hp,closed q (by simp) fx p (by simp [hp]) a.symm⟩
    · exact ⟨x,hi,fx⟩
  have all := h.2 F init (fun x hx fx y hy xy =>
    closed x (by simp [hx]) fx y (by simp [hy]) xy)
  intro x hx
  rcases List.mem_cons.mp hx with hq | hi
  · subst x
    exact closed p (by simp [hp]) (all p hp) q (by simp) a
  · exact all x hi

structure Box where
  lo : Cell
  hi : Cell

def Box.inside (b : Box) (p : Cell) : Prop :=
  b.lo.1 ≤ p.1 ∧ p.1 ≤ b.hi.1 ∧ b.lo.2 ≤ p.2 ∧ p.2 ≤ b.hi.2

instance (b : Box) (p : Cell) : Decidable (b.inside p) := by
  unfold Box.inside
  infer_instance

def Box.span (b : Box) : Int := (b.hi.1-b.lo.1) + (b.hi.2-b.lo.2)

def Box.encloses (a b : Box) : Prop :=
  a.lo.1 ≤ b.lo.1 ∧ b.hi.1 ≤ a.hi.1 ∧ a.lo.2 ≤ b.lo.2 ∧ b.hi.2 ≤ a.hi.2

theorem Box.subset {a b : Box} (h : a.encloses b) {p : Cell} (hp : b.inside p) :
    a.inside p := by
  unfold Box.encloses at h
  unfold Box.inside at *
  omega

-- 从盒内跨出的一条边只需将一侧扩展一格。
theorem Box.enlarge {b : Box} {p q : Cell} (hp : b.inside p) (hq : ¬ b.inside q)
    (a : Adj p q) : ∃ c : Box, c.encloses b ∧ c.inside q ∧ c.span = b.span + 1 := by
  unfold Adj at a
  unfold Box.inside at hp hq
  by_cases hl : q.1 < b.lo.1
  · refine ⟨⟨(b.lo.1-1,b.lo.2),b.hi⟩,?_⟩
    simp only [Box.encloses, Box.inside, Box.span]
    omega
  by_cases hr : b.hi.1 < q.1
  · refine ⟨⟨b.lo,(b.hi.1+1,b.hi.2)⟩,?_⟩
    simp only [Box.encloses, Box.inside, Box.span]
    omega
  by_cases ht : q.2 < b.lo.2
  · refine ⟨⟨(b.lo.1,b.lo.2-1),b.hi⟩,?_⟩
    simp only [Box.encloses, Box.inside, Box.span]
    omega
  · refine ⟨⟨b.lo,(b.hi.1,b.hi.2+1)⟩,?_⟩
    simp only [Box.encloses, Box.inside, Box.span]
    omega

def Box.count (b : Box) : List Cell → Nat
  | [] => 0
  | p :: s => (if b.inside p then 1 else 0) + b.count s

theorem Box.count_le (b : Box) (s : List Cell) : b.count s ≤ s.length := by
  induction s with
  | nil => simp [Box.count]
  | cons x s ih =>
    rw [Box.count, List.length_cons]
    split <;> omega

theorem Box.more {a b : Box} (h : a.encloses b) (s : List Cell) :
    b.count s ≤ a.count s := by
  induction s with
  | nil => simp [Box.count]
  | cons x s ih =>
    by_cases hx : b.inside x
    · simp [Box.count, hx, Box.subset h hx]
      omega
    · simp only [Box.count, hx, if_neg, not_false_eq_true]
      split <;> omega

theorem Box.gain {a b : Box} (h : a.encloses b) {p : Cell}
    (ha : a.inside p) (hb : ¬ b.inside p) {s : List Cell} (hp : p ∈ s) :
    b.count s < a.count s := by
  induction s with
  | nil => simp at hp
  | cons x s ih =>
    rcases List.mem_cons.mp hp with he | hi
    · subst x
      have hh := Box.more h s
      simp [Box.count, ha, hb]
      omega
    · have hh := ih hi
      by_cases hx : b.inside x
      · simp [Box.count, hx, Box.subset h hx]
        omega
      · simp only [Box.count, hx, if_neg, not_false_eq_true]
        split <;> omega

theorem Box.positive {a : Box} {p : Cell} (ha : a.inside p)
    {s : List Cell} (hp : p ∈ s) : 0 < a.count s := by
  induction s with
  | nil => simp at hp
  | cons x s ih =>
    rcases List.mem_cons.mp hp with he | hi
    · subst x
      simp [Box.count, ha]
      omega
    · have hh := ih hi
      rw [Box.count]
      split <;> omega

-- 连通性保证尚未包住全体时有一条边从盒内走到盒外。
theorem boundary {s : List Cell} (h : Connected s) (b : Box)
    (start : ∃ p, p ∈ s ∧ b.inside p)
    (more : ¬ ∀ q, q ∈ s → b.inside q) :
    ∃ c : Box, (∃ q, q ∈ s ∧ c.inside q) ∧ c.span = b.span + 1 ∧
      b.count s < c.count s := by
  have edge : ∃ p, p ∈ s ∧ b.inside p ∧ ∃ q, q ∈ s ∧ Adj p q ∧ ¬ b.inside q := by
    apply Classical.byContradiction
    intro he
    apply more
    apply h.2 b.inside start
    intro p mp bp q mq a
    exact Classical.byContradiction (fun nb => he ⟨p,mp,bp,q,mq,a,nb⟩)
  obtain ⟨p,_mp,hp,q,mq,a,hq⟩ := edge
  obtain ⟨c,env,cq,span⟩ := Box.enlarge hp hq a
  exact ⟨c,⟨q,mq,cq⟩,span,Box.gain env cq hq mq⟩

-- 成长不变量是已经覆盖的点数至少比当前横纵跨度之和多一。
theorem grow {s : List Cell} (h : Connected s) (fuel : Nat) (b : Box)
    (start : ∃ p, p ∈ s ∧ b.inside p)
    (ok : b.span + 1 ≤ (b.count s : Int))
    (left : s.length ≤ b.count s + fuel) :
    ∃ c : Box, (∀ q, q ∈ s → c.inside q) ∧ c.span + 1 ≤ (s.length : Int) := by
  induction fuel generalizing b with
  | zero =>
    have complete : ∀ q, q ∈ s → b.inside q := by
      apply Classical.byContradiction
      intro no
      obtain ⟨c,_,_,greater⟩ := boundary h b start no
      have cap := Box.count_le c s
      omega
    have cap := Box.count_le b s
    exact ⟨b,complete,by omega⟩
  | succ n ih =>
    by_cases done : ∀ q, q ∈ s → b.inside q
    · have cap := Box.count_le b s
      exact ⟨b,done,by omega⟩
    obtain ⟨c,init,span,greater⟩ := boundary h b start done
    exact ih c init (by omega) (by omega)

theorem Connected.bbox {s : List Cell} (h : Connected s) :
    ∃ b : Box, (∀ q, q ∈ s → b.inside q) ∧ b.span + 1 ≤ (s.length : Int) := by
  obtain ⟨p,hp⟩ := h.1
  let b : Box := ⟨p,p⟩
  have mem : b.inside p := by simp [b, Box.inside]
  have pos := Box.positive mem hp
  have zero : b.span = 0 := by simp [b, Box.span]
  exact grow h s.length b ⟨p,hp,mem⟩ (by omega) (by omega)

theorem in_append (s t : List Cell) (x : Cell) :
    x ∈ s ++ t ↔ x ∈ s ∨ x ∈ t := by
  induction s with
  | nil => simp
  | cons y s ih =>
    simp only [List.cons_append, List.mem_cons, ih]
    exact (or_assoc).symm

-- 各已接触的管只取一个与分量共边的代表格，加到分量中。
theorem Connected.neighbors {s : List Cell} (h : Connected s) (t : List Cell)
    (meet : ∀ x, x ∈ t → ∃ y, y ∈ s ∧ Adj y x) : Connected (t ++ s) := by
  induction t with
  | nil => simpa using h
  | cons x t ih =>
    obtain ⟨y,hy,a⟩ := meet x (by simp)
    have tail := ih (fun z hz => meet z (by simp [hz]))
    exact tail.add (p := y) ((in_append _ _ _).2 (.inr hy)) a

-- 宏格 (u,v) 的横坐标是 [4u−2,4u+1]，纵坐标亦然。
-- cut 按单位小格计，取正值表示该臂缩短、尖端后退，负值表示伸长。
-- t 为横向展宽容限，普通管和裁短管可取 0。
structure Tip where
  cell : Cell
  cut : Int

def west (D t : Int) (a : Tip) : Prop :=
  a.cell.1 ≤ 1-4*D-a.cut ∧ -2-t ≤ a.cell.2 ∧ a.cell.2 ≤ 1+t
def east (D t : Int) (a : Tip) : Prop :=
  4*D-2+a.cut ≤ a.cell.1 ∧ -2-t ≤ a.cell.2 ∧ a.cell.2 ≤ 1+t
def north (D t : Int) (a : Tip) : Prop :=
  a.cell.2 ≤ 1-4*D-a.cut ∧ -2-t ≤ a.cell.1 ∧ a.cell.1 ≤ 1+t
def south (D t : Int) (a : Tip) : Prop :=
  4*D-2+a.cut ≤ a.cell.2 ∧ -2-t ≤ a.cell.1 ∧ a.cell.1 ≤ 1+t

def satisfies (arm : Option Tip) (F : Tip → Prop) : Prop :=
  match arm with
  | none => True
  | some a => F a

def point : Option Tip → List Cell
  | none => []
  | some a => [a.cell]

def cutFee : Option Tip → Int
  | none => 0
  | some a => a.cut

structure Arms where
  w : Option Tip
  e : Option Tip
  n : Option Tip
  s : Option Tip

def Arms.tips (a : Arms) := point a.w ++ point a.e ++ point a.n ++ point a.s
def Arms.r (a : Arms) : Nat := a.tips.length
def Arms.fee (a : Arms) : Int := cutFee a.w + cutFee a.e + cutFee a.n + cutFee a.s

def Arms.placed (a : Arms) (D t : Int) : Prop :=
  satisfies a.w (west D t) ∧ satisfies a.e (east D t) ∧
  satisfies a.n (north D t) ∧ satisfies a.s (south D t)

def Arms.touch (a : Arms) (s : List Cell) : Prop :=
  ∀ x, x ∈ a.tips → ∃ y, y ∈ s ∧ Adj y x

-- 先只看坐标。相邻两臂的横纵跨度都要付费；对面两臂至少付一整轴；
-- 三臂只在缺臂方向损失一侧宽度；四臂的费用不依赖任何展宽。
set_option maxHeartbeats 1200000 in
theorem Arms.span {a : Arms} {D t : Int} {b : Box}
    (place : a.placed D t)
    (contain : ∀ x, x ∈ a.tips → b.inside x) :
    (a.r = 2 → 8*D-6+a.fee-2*t ≤ b.span) ∧
    (a.r = 3 → 12*D-6+a.fee-t ≤ b.span) ∧
    (a.r = 4 → 16*D-6+a.fee ≤ b.span) := by
  rcases a with ⟨w,e,n,s⟩
  cases w <;> cases e <;> cases n <;> cases s <;>
    simp [Arms.r, Arms.tips, Arms.placed, Arms.fee, point, cutFee,
      satisfies, west, east, north, south, Box.span, Box.inside] at place contain ⊢
  all_goals omega

-- 主结论。s 是管外连通分量，r 是已选的不同方位数。每个方位只取
-- 一个实际接触格，其他接触不计，也不假定端点在最靠近轴心的位置。
theorem contact_cost {s : List Cell} {a : Arms} {D t : Int}
    (conn : Connected s) (touch : a.touch s) (place : a.placed D t) :
    (a.r = 2 → 8*D-7+a.fee-2*t ≤ (s.length : Int)) ∧
    (a.r = 3 → 12*D-8+a.fee-t ≤ (s.length : Int)) ∧
    (a.r = 4 → 16*D-9+a.fee ≤ (s.length : Int)) := by
  obtain ⟨b,box,upper⟩ := (conn.neighbors a.tips touch).bbox
  have cover : ∀ x, x ∈ a.tips → b.inside x :=
    fun x hx => box x ((in_append _ _ _).2 (.inl hx))
  obtain ⟨two,three,four⟩ := Arms.span place cover
  rw [List.length_append] at upper
  change b.span + 1 ≤ ((a.r + s.length : Nat) : Int) at upper
  exact ⟨fun h => by have := two h; omega,
         fun h => by have := three h; omega,
         fun h => by have := four h; omega⟩

theorem standard_cost {s : List Cell} {a : Arms} {D : Int}
    (conn : Connected s) (touch : a.touch s) (place : a.placed D 0) :
    (a.r = 2 → 8*D-7+a.fee ≤ (s.length : Int)) ∧
    (a.r = 3 → 12*D-8+a.fee ≤ (s.length : Int)) ∧
    (a.r = 4 → 16*D-9+a.fee ≤ (s.length : Int)) := by
  simpa using contact_cost conn touch place

theorem Connected.positive {s : List Cell} (h : Connected s) : 0 < s.length := by
  obtain ⟨p,hp⟩ := h.1
  cases s <;> simp_all

theorem Arms.at_most_four (a : Arms) : a.r ≤ 4 := by
  rcases a with ⟨w,e,n,s⟩
  cases w <;> cases e <;> cases n <;> cases s <;>
    simp [Arms.r, Arms.tips, point]

-- 对接总费用证明的自然数形式。费 w 为该分量所涉各臂后退格数之和。
theorem local_bounds {s : List Cell} {a : Arms} {D w : Nat}
    (depth : 0 < D) (conn : Connected s) (touch : a.touch s)
    (place : a.placed D 0) (fee : a.fee = (w : Int)) (cross : 2 ≤ a.r) :
    (a.r = 2 ∧ 8*D-7+w ≤ s.length) ∨
    (a.r = 3 ∧ 12*D-8+w ≤ s.length) ∨
    (a.r = 4 ∧ 16*D-9+w ≤ s.length) := by
  obtain ⟨p,q,r⟩ := standard_cost conn touch place
  have bound := a.at_most_four
  by_cases h : a.r = 2
  · have := p h
    exact .inl ⟨h,by omega⟩
  by_cases k : a.r = 3
  · have := q k
    exact .inr (.inl ⟨k,by omega⟩)
  have z : a.r = 4 := by omega
  have := r z
  exact .inr (.inr ⟨z,by omega⟩)

#print axioms Connected.bbox
#print axioms Arms.span
#print axioms contact_cost
#print axioms standard_cost
#print axioms local_bounds

end Junction
