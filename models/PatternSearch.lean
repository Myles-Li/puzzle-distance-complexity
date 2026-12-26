/-
  SPDX-License-Identifier: MIT
  核对模型中共用预算的逐轴估计、半转反序、一步逆序变动及搜索闭包。
  只用 Lean 4.8 的 Init。具体读序投影、停车路径的存在和标记格的几何留在纸面。
-/
import Init
set_option maxHeartbeats 1000000
namespace PatternSearch

/- 把一个数字跨过至多 k 个相邻数字。该抽象每一步
   允许两种读序中任选一种平移，另一种保持不变。 -/
def smaller (v : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if x < v then 1 else 0) + smaller v xs

def inv : List Nat → Nat
  | [] => 0
  | x :: xs => smaller x xs + inv xs

theorem one_swap (a b : Nat) (xs : List Nat) :
    inv (a :: b :: xs) ≤ inv (b :: a :: xs) + 1 ∧
    inv (b :: a :: xs) ≤ inv (a :: b :: xs) + 1 := by
  simp only [inv, smaller]
  split <;> split <;> omega

theorem front (x : Nat) (l r : List Nat) : (x::l) ++ r = x::(l ++ r) := rfl

theorem shift_count (v a : Nat) (block tail : List Nat) :
    smaller v (a :: (block ++ tail)) = smaller v (block ++ (a :: tail)) := by
  induction block with
  | nil => rfl
  | cons b bs ih =>
    change (if a<v then 1 else 0) + ((if b<v then 1 else 0) + smaller v (bs ++ tail)) =
      (if b<v then 1 else 0) + smaller v (bs ++ (a::tail))
    rw [← ih]
    rw [smaller]
    omega

theorem shift_inv (a : Nat) (block tail : List Nat) :
    inv (a :: (block ++ tail)) ≤ inv (block ++ (a :: tail)) + block.length ∧
    inv (block ++ (a :: tail)) ≤ inv (a :: (block ++ tail)) + block.length := by
  induction block with
  | nil => simp
  | cons b bs ih =>
    have cnt := shift_count b a bs tail
    have swap := one_swap a b (bs ++ tail)
    have eq : inv (b :: a :: (bs ++ tail)) =
        smaller b (bs ++ (a :: tail)) + inv (a :: (bs ++ tail)) := by
      rw [inv, cnt]
    simp only [front, List.length_cons]
    rw [show inv (b :: (bs ++ (a :: tail))) =
       smaller b (bs ++ (a :: tail)) + inv (bs ++ (a :: tail)) from rfl]
    omega

theorem jump (a : Nat) (pre block tail : List Nat) :
    inv (pre ++ (a :: (block ++ tail))) ≤ inv (pre ++ (block ++ (a :: tail))) + block.length ∧
    inv (pre ++ (block ++ (a :: tail))) ≤ inv (pre ++ (a :: (block ++ tail))) + block.length := by
  induction pre with
  | nil => exact shift_inv a block tail
  | cons x xs ih =>
    have cnt : smaller x (xs ++ (a :: (block ++ tail))) =
               smaller x (xs ++ (block ++ (a :: tail))) := by
      clear ih
      induction xs with
      | nil => exact shift_count x a block tail
      | cons z zs inductionStep =>
          exact congrArg (fun n => (if z<x then 1 else 0) + n) inductionStep
    change smaller x (xs ++ (a :: (block ++ tail))) + inv (xs ++ (a :: (block ++ tail))) ≤
      smaller x (xs ++ (block ++ (a :: tail))) + inv (xs ++ (block ++ (a :: tail))) + block.length ∧
      smaller x (xs ++ (block ++ (a :: tail))) + inv (xs ++ (block ++ (a :: tail))) ≤
      smaller x (xs ++ (a :: (block ++ tail))) + inv (xs ++ (a :: (block ++ tail))) + block.length
    omega

inductive Jump (k : Nat) : List Nat → List Nat → Prop
  | left (a : Nat) (pre block tail : List Nat) (lim : block.length ≤ k) :
      Jump k (pre ++ (a :: (block ++ tail))) (pre ++ (block ++ (a :: tail)))
  | right (a : Nat) (pre block tail : List Nat) (lim : block.length ≤ k) :
      Jump k (pre ++ (block ++ (a :: tail))) (pre ++ (a :: (block ++ tail)))

theorem oneJump {k : Nat} {x y : List Nat} (j : Jump k x y) : inv x ≤ inv y + k := by
  cases j with
  | left a pre block tail lim => exact Nat.le_trans (jump a pre block tail).1 (Nat.add_le_add_left lim _)
  | right a pre block tail lim => exact Nat.le_trans (jump a pre block tail).2 (Nat.add_le_add_left lim _)

abbrev PairRead := List Nat × List Nat

inductive Step (k : Nat) : PairRead → PairRead → Prop
  | row {x y z : List Nat} (j : Jump k x y) : Step k (x,z) (y,z)
  | col {x y z : List Nat} (j : Jump k x y) : Step k (z,x) (z,y)

inductive Walk {X : Type} (edge : X → X → Prop) (start : X) : Nat → X → Prop
  | zero : Walk edge start 0 start
  | push {len : Nat} {x y : X} (w : Walk edge start len x) (e : edge x y) :
      Walk edge start (len+1) y

def phi (x : PairRead) := inv x.1 + inv x.2

theorem movement {k len : Nat} {x y : PairRead} (p : Walk (Step k) x len y) :
    phi x ≤ phi y + k*len := by
  induction p with
  | zero => simp
  | @push m a b _ e ih =>
    have h : phi a ≤ phi b + k := by
      cases e with
      | row j => have := oneJump j; simp only [phi]; omega
      | col j => have := oneJump j; simp only [phi]; omega
    rw [Nat.mul_succ]
    omega

-- 读序编号重排为 0 到 N−1，分别表示反序和正序。
def rev : Nat → List Nat
  | 0 => []
  | n+1 => n :: rev n

def asc (a : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => a :: asc (a+1) n

theorem small_rev {n a : Nat} (hn : n ≤ a) : smaller a (rev n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : n < a := by omega
    rw [rev, smaller, if_pos h, ih (by omega)]
    omega

theorem small_asc {n a b : Nat} (hn : a ≤ b) : smaller a (asc b n) = 0 := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [asc, smaller, if_neg (by omega), ih (by omega)]

theorem asc_inv (a n : Nat) : inv (asc a n) = 0 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [asc, inv, small_asc (by omega), ih]

theorem inv_rev (n : Nat) : inv (rev (n+1)) + inv (rev (n+1)) = (n+1)*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rev, inv, small_rev (by omega)]
    rw [Nat.mul_succ (n+2), Nat.succ_mul (n+1)]
    omega

theorem reverse_cost {k len : Nat}
    (p : Walk (Step k)
      (rev (k*(k+2)), rev (k*(k+2))) len
      (asc 0 (k*(k+2)), asc 0 (k*(k+2)))) (hk : 1 ≤ k) :
    (k+2)*(k*(k+2)-1) ≤ len := by
  have h := movement p
  have hp : 1 ≤ k*(k+2) := Nat.le_trans hk (Nat.le_mul_of_pos_right _ (by omega))
  have e : inv (rev (k*(k+2))) + inv (rev (k*(k+2))) = k*(k+2)*(k*(k+2)-1) := by
    have hh := inv_rev (k*(k+2)-1)
    rw [Nat.sub_add_cancel hp] at hh
    exact hh
  simp only [phi, asc_inv, Nat.add_zero, Nat.zero_add, e] at h
  rw [Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h hk

#print axioms reverse_cost


-- 逐轴支付：半转原坐标 x 和 y 之和为 n+1，在中心带内临停到 p。
def gap (x y : Nat) : Nat := (x-y)+(y-x)
def charged (b x y : Nat) : Nat := if gap x y ≤ 16*b then 16*b else 0

theorem axial {x y p b : Nat} (park : gap (2*p) (x+y) ≤ 16*b) :
    gap x p + gap p y ≤ gap x y + charged b x y := by
  unfold charged
  unfold gap at *
  split <;> omega

theorem triangle (x y z : Nat) : gap y z ≤ gap x y + gap x z := by
  unfold gap
  omega

theorem axial_adjusted {x y p b u v : Nat} (park : gap (2*p) (x+y) ≤ 16*b) :
    gap x u + gap u p + gap p v + gap v y ≤
    gap x y + charged b x y + 2*(gap x u + gap v y) := by
  have h := axial park
  have a := triangle x u p
  have d := triangle y p v
  have s : gap y p = gap p y := Nat.add_comm _ _
  have t : gap y v = gap v y := Nat.add_comm _ _
  omega

-- 每个模式的同一预算用扣去一个标记来表示，顺序不限。
-- 无标记块每次移动可以从模式外任选一个尚有余款的标记支付。
inductive Debit {T : Type} (i : T) : List T → List T → Prop
  | head (w : List T) : Debit i (i::w) w
  | skip {w w' : List T} (j : T) (d : Debit i w w') : Debit i (j::w) (j::w')

inductive Pay {T Y : Type} (step : Y → T → Y → Prop) (goal : Y) :
      List T → Y → Prop
  | done (w : List T) : Pay step goal w goal
  | push {i : T} {x y : Y} {w w' : List T} (d : Debit i w w') (s : step x i y)
       (rest : Pay step goal w' y) : Pay step goal w x

variable {T X P : Type} {Y : P → Type} {E : X → X → Prop}
variable {project : (p : P) → X → Y p} {rule : (p : P) → Y p → T → Y p → Prop}
variable {goal start x : X} {w : List T} {len R C : Nat} {h : X → Nat}

def Covers (project : (p : P) → X → Y p) (rule : (p : P) → Y p → T → Y p → Prop)
      (goal x : X) (w : List T) : Prop :=
    ∀ p, Pay (rule p) (project p goal) w (project p x)

-- 同一步的支付标记对所有模式一致。由真实路径生成预算，以及沿反向路径搬运预算。
def Projects (E : X → X → Prop) (project : (p : P) → X → Y p)
      (rule : (p : P) → Y p → T → Y p → Prop) : Prop :=
    ∀ x y, E x y → ∃ i, ∀ p, rule p (project p y) i (project p x)

theorem liftWallet (proj : Projects E project rule) (init : Covers project rule goal start w)
    (p : Walk E start len x) :
    ∃ w' : List T, Covers project rule goal x w' ∧ w'.length = w.length+len := by
  induction p with
  | zero => exact ⟨w, init, rfl⟩
  | @push _ y z _ e ih =>
    obtain ⟨v, cv, size⟩ := ih
    obtain ⟨i, paid⟩ := proj y z e
    refine ⟨i :: v, fun a => .push (.head v) (paid a) (cv a), ?_⟩
    rw [List.length_cons, size]
    omega

theorem budget_admissible (proj : Projects E project rule)
    (bound : ∀ y l, Covers project rule goal y l → h y ≤ l.length)
    (p : Walk E goal len x) : h x ≤ len := by
  have base : Covers project rule goal goal [] := fun _ => .done []
  obtain ⟨l, cv, el⟩ := liftWallet proj base p
  have := bound _ _ cv
  simp at el
  omega

-- 最小键值优先、严格改良时重开、松弛所有后继给出的终止时闭包。
-- 若代价 g 已扩展，且下一步的新键值严格更低，后者必曾以不高于 g+1 扩展。
structure Closed (E : X → X → Prop) (h : X → Nat) (start : X) (C : Nat)
    (expanded : X → Nat → Prop) : Prop where
  seed : h start < C → expanded start 0
  relax : ∀ y z g, expanded y g → E y z → g + 1 + h z < C →
     ∃ j, j ≤ g+1 ∧ expanded z j

theorem lowKey (proj : Projects E project rule)
    (bound : ∀ y l, Covers project rule goal y l → h y ≤ l.length)
    (initial : Covers project rule goal start w)
    (margin : w.length + 2*R < C)
    (p : Walk E start len x) (short : len ≤ R) :
    len + h x < C := by
  obtain ⟨l, cv, el⟩ := liftWallet proj initial p
  have := bound _ _ cv
  omega

theorem ball_expanded {expanded : X → Nat → Prop} (closed : Closed E h start C expanded)
    (proj : Projects E project rule)
    (bound : ∀ y l, Covers project rule goal y l → h y ≤ l.length)
    (initial : Covers project rule goal start w)
    (margin : w.length + 2*R < C)
    (p : Walk E start len x) (short : len ≤ R) :
    ∃ j, j ≤ len ∧ expanded x j := by
  induction p with
  | zero =>
    have := bound _ _ initial
    exact ⟨0, Nat.le_refl 0, closed.seed (by omega)⟩
  | @push n y z prev e ih =>
    have key := lowKey proj bound initial margin (.push prev e) short
    obtain ⟨j,hj,ex⟩ := ih (by omega)
    obtain ⟨k,hk,ex'⟩ := closed.relax y z j ex e (by omega)
    exact ⟨k,by omega,ex'⟩

-- 将每个选择串映为最终盘。若前面选择相同，当前标记必须能区分三个选择。
abbrev Code (m : Nat) := Fin m → Fin 3

def Marked {m : Nat} (out : Code m → X) (read : Fin m → X → Nat) : Prop :=
  ∀ a b i, (∀ j, j.val < i.val → a j = b j) →
    read i (out a) = read i (out b) → a i = b i

theorem distinguish {m : Nat} {out : Code m → X} {read : Fin m → X → Nat}
    (markers : Marked out read) (a b : Code m) (same : out a = out b) : a = b := by
  have aux : ∀ k : Nat, ∀ i : Fin m, i.val < k → a i = b i := by
    intro k
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi
      exact markers a b i (fun j hj => ih j (by omega)) (congrArg (read i) same)
  funext i
  exact aux m i i.isLt

theorem search_lower {m : Nat} {out : Code m → X} {read : Fin m → X → Nat}
    {expanded : X → Nat → Prop} (closed : Closed E h start C expanded)
    (proj : Projects E project rule)
    (bound : ∀ y l, Covers project rule goal y l → h y ≤ l.length)
    (initial : Covers project rule goal start w)
    (margin : w.length + 2*R < C)
    (paths : ∀ a, ∃ j, j ≤ R ∧ Walk E start j (out a))
    (markers : Marked out read) :
    (∀ a, ∃ j, j ≤ R ∧ expanded (out a) j) ∧
    (∀ a b, out a = out b → a = b) := by
  refine ⟨?_, distinguish markers⟩
  intro a
  obtain ⟨j, hj, p⟩ := paths a
  obtain ⟨k, hk, ex⟩ := ball_expanded closed proj bound initial margin p hj
  exact ⟨k,Nat.le_trans hk hj,ex⟩

theorem margin_numeric {n b2 M len m : Nat}
    (size : 4096*b2 ≤ n)
    (cost : len ≤ M+548*(n*b2)) (revbound : M+n*n ≤ C+4)
    (blocks : 16*m ≤ n*n) (radius : R+2 ≤ 6*m) :
    len+2*R < C := by
  have h := Nat.mul_le_mul_left n size
  rw [← Nat.mul_assoc, Nat.mul_comm n 4096, Nat.mul_assoc] at h
  omega

#print axioms axial_adjusted
#print axioms budget_admissible
#print axioms lowKey
#print axioms search_lower
#print axioms margin_numeric


/-
  局部几何。X 为格子，free 为没有其他跟踪块的格子。
  单独记录一个被推的跟踪块以及空格，其他被跟踪位置不得改动。
  Travel 的末两参数依次为全部步数、本块收费次数。
-/
inductive Travel (adj : X → X → Prop) (free : X → Prop) :
    X → X → X → X → Nat → Nat → Prop
  | stop (tile blank : X) : Travel adj free tile blank tile blank 0 0
  | pass {tile b c target stopAt : X} {steps paid : Nat}
      (edge : adj b c) (empty : free c) (avoid : c ≠ tile)
      (rest : Travel adj free tile c target stopAt steps paid) :
      Travel adj free tile b target stopAt (steps+1) paid
  | slide {tile b target stopAt : X} {steps paid : Nat}
      (edge : adj b tile)
      (rest : Travel adj free b tile target stopAt steps paid) :
      Travel adj free tile b target stopAt (steps+1) (paid+1)

theorem joinTravel {free : X → Prop} {u v r s t z : X} {i j k l : Nat}
    (first : Travel E free u v r s i j) (second : Travel E free r s t z k l) :
    Travel E free u v t z (i+k) (j+l) := by
  induction first with
  | stop => simp; exact second
  | pass edge vert ne _ ih =>
    rw [Nat.succ_add]
    exact .pass edge vert ne (ih second)
  | slide edge _ ih =>
    rw [Nat.succ_add, Nat.succ_add]
    exact .slide edge (ih second)

-- 一条直线与邻接的绕行线。起止位置以外无须对整盘提出要求。
structure Lanes (adj : X → X → Prop) (free : X → Prop) (endAt : Nat)
    (main side : Nat → X) : Prop where
  push : ∀ i, i < endAt → adj (main (i+1)) (main i)
  distinct : ∀ i, i < endAt → main (i+1) ≠ main i
  out : ∀ i, i ≤ endAt → adj (main i) (side i)
  back : ∀ i, i ≤ endAt → adj (side i) (main i)
  bypass : ∀ i, i < endAt → adj (side i) (side (i+1))
  clearMain : ∀ i, i ≤ endAt → free (main i)
  clearSide : ∀ i, i ≤ endAt → free (side i)
  apart : ∀ i j, i ≤ endAt → j ≤ endAt → side i ≠ main j

theorem push_line {free : X → Prop} {main side : Nat → X} {last : Nat}
    (lanes : Lanes E free last main side)
    (d i : Nat) (lim : i+d+1 ≤ last) :
    Travel E free (main i) (main (i+1)) (main (i+d+1)) (main (i+d)) (5*d+1) (d+1) := by
  induction d generalizing i with
  | zero =>
    exact .slide (lanes.push i (by omega)) (.stop _ _)
  | succ d ih =>
    have next := ih (i+1) (by omega)
    rw [show i+1+d = i+(d+1) from by omega] at next
    have move :
        Travel E free (main i) (main (i+1)) (main (i+(d+1)+1)) (main (i+(d+1)))
              (5*d+1+1+1+1+1+1) (d+1+1) := by
      refine .slide (lanes.push i (by omega)) ?_
      refine .pass (lanes.out i (by omega)) (lanes.clearSide i (by omega))
               (lanes.apart i (i+1) (by omega) (by omega)) ?_
      refine .pass (lanes.bypass i (by omega)) (lanes.clearSide (i+1) (by omega))
               (lanes.apart (i+1) (i+1) (by omega) (by omega)) ?_
      refine .pass (lanes.bypass (i+1) (by omega)) (lanes.clearSide (i+2) (by omega))
               (lanes.apart (i+2) (i+1) (by omega) (by omega)) ?_
      exact .pass (lanes.back (i+2) (by omega)) (lanes.clearMain (i+2) (by omega))
              (lanes.distinct (i+1) (by omega)) next
    rw [show 5*(d+1)+1=5*d+1+1+1+1+1+1 from by omega]
    exact move

-- 在真实直角坐标中实例化两条相邻直线。左、上对应于符号翻转，横向对应于交换坐标。
abbrev Pos := Int × Int
def Neighbor (a b : Pos) : Prop :=
  (a.1 = b.1 ∧ (a.2+1=b.2 ∨ b.2+1=a.2)) ∨
  (a.2 = b.2 ∧ (a.1+1=b.1 ∨ b.1+1=a.1))

theorem grid_line {free : Pos → Prop} {row c c' : Int}
    (side : c+1=c' ∨ c'+1=c)
    (d : Nat)
    (openStrip : ∀ u, row ≤ u → u ≤ row + d + 1 → free (u,c) ∧ free (u,c')) :
    Travel Neighbor free (row,c) (row+1,c) (row+d+1,c) (row+d,c) (5*d+1) (d+1) := by
  let main := fun i : Nat => (row+(i:Int), c)
  let other := fun i : Nat => (row+(i:Int), c')
  have lanes : Lanes Neighbor free (d+1) main other := by
    constructor
    · intro i _hi; exact Or.inr ⟨rfl,Or.inr (by simp [main, Int.add_assoc])⟩
    · intro i _hi; simp only [main, ne_eq, Prod.mk.injEq]; omega
    · intro i _hi; exact Or.inl ⟨rfl,side⟩
    · intro i _hi; exact Or.inl ⟨rfl,side.symm⟩
    · intro i _hi; exact Or.inr ⟨rfl,Or.inl (by simp [other, Int.add_assoc])⟩
    · exact fun i hi => (openStrip _ (by omega) (by omega)).1
    · exact fun i hi => (openStrip _ (by omega) (by omega)).2
    · intro i j _hi _hj; simp only [main, other, ne_eq, Prod.mk.injEq]; omega
  have run := push_line lanes d 0 (by omega)
  simp only [main, Nat.zero_add, Int.ofNat_zero, Int.add_zero, Int.ofNat_succ, Int.add_assoc] at run
  rw [Int.add_assoc row d]
  exact run

#print axioms grid_line


-- 交换行列。其他方向只改变坐标约定。
def transP (a : Pos) : Pos := (a.2,a.1)
theorem turnGrid {f : Pos → Prop} {u v t z : Pos} {i k : Nat}
    (p : Travel Neighbor (fun x => f (transP x)) u v t z i k) :
    Travel Neighbor f (transP u) (transP v) (transP t) (transP z) i k := by
  induction p with
  | stop => exact .stop _ _
  | pass edge vert ne _ ih =>
    refine .pass ?_ vert ?_ ih
    · exact Or.symm edge
    intro e
    exact ne (congrArg transP e)
  | slide edge _ ih => exact .slide (Or.symm edge) ih

-- 一次横行及最后入位。起始空格在通行行的上方。
-- 参数 r 为通行行，p 为停车列。最末一段只需停车列的左邻。
theorem horizontal {f : Pos → Prop} {r c p : Int} {h : Nat}
    (dest : p=c+h+1)
    (lane : ∀ j, c ≤ j → j ≤ p → f (r,j) ∧ f (r-1,j))
    (garage : f (r+1,p-1) ∧ f (r+1,p)) :
    Travel Neighbor f (r,c) (r-1,c) (r+1,p) (r,p) (5*h+6) (h+2) := by
  have hrun := grid_line (free := fun x => f (transP x))
    (row := c) (c := r) (c' := r-1)
    (Or.inr (by omega)) h (fun j a b => lane j a (by omega))
  have run := turnGrid hrun
  simp only [transP] at run
  rw [←dest, show c+h=p-1 by omega] at run
  have beginRoute :
      Travel Neighbor f (r,c) (r-1,c) (r,c) (r,c+1) 2 0 := by
    refine .pass (c := (r-1,c+1)) (Or.inl ⟨rfl, Or.inl rfl⟩)
      (lane (c+1) (by omega) (by omega)).2 (by simp; omega) ?_
    refine .pass (c := (r,c+1)) (Or.inr ⟨rfl, Or.inl (by simp)⟩)
      (lane (c+1) (by omega) (by omega)).1 (by simp; omega) (.stop _ _)
  have finishRoute :
      Travel Neighbor f (r,p) (r,p-1) (r+1,p) (r,p) 3 1 := by
    refine .pass (c := (r+1,p-1)) (Or.inr ⟨rfl, Or.inl rfl⟩)
      garage.1 (by simp; omega) ?_
    refine .pass (c := (r+1,p)) (Or.inl ⟨rfl, Or.inl (by simp)⟩)
      garage.2 (by simp; omega) ?_
    exact .slide (Or.inr ⟨rfl, Or.inr rfl⟩) (.stop _ _)
  have all := joinTravel (joinTravel beginRoute run) finishRoute
  rw [show 2+(5*h+1)+3 = 5*h+6 by omega, Nat.zero_add] at all
  exact all

theorem directPark {f : Pos → Prop} {r p : Int}
    (bypass : f (r-1,p+1) ∧ f (r,p+1))
    (garage : f (r+1,p+1) ∧ f (r+1,p)) :
    Travel Neighbor f (r,p) (r-1,p) (r+1,p) (r,p) 5 1 := by
  refine .pass (c := (r-1,p+1)) (Or.inl ⟨rfl, Or.inl rfl⟩)
      bypass.1 (by simp; omega) ?_
  refine .pass (c := (r,p+1)) (Or.inr ⟨rfl, Or.inl (by simp)⟩)
      bypass.2 (by simp; omega) ?_
  refine .pass (c := (r+1,p+1)) (Or.inr ⟨rfl, Or.inl rfl⟩)
      garage.1 (by simp; omega) ?_
  refine .pass (c := (r+1,p)) (Or.inl ⟨rfl, Or.inr rfl⟩)
      garage.2 (by simp; omega) ?_
  exact .slide (Or.inr ⟨rfl, Or.inr rfl⟩) (.stop _ _)

-- 经过竖向直线、横向转弯、最后入位。横向距离可为零。
theorem local_parking {f : Pos → Prop} {a c c' r p : Int} {d t : Nat}
    (side : c+1=c' ∨ c'+1=c) (down : r=a+d+1) (right : p=c+t)
    (strip : ∀ u, a ≤ u → u ≤ r → f (u,c) ∧ f (u,c'))
    (lane : ∀ j, c ≤ j → j ≤ p+1 → f (r,j) ∧ f (r-1,j))
    (garage : f (r+1,p-1) ∧ f (r+1,p) ∧ f (r+1,p+1)) :
    ∃ k, k ≤ 5*(d+t+2) ∧
      Travel Neighbor f (a,c) (a+1,c) (r+1,p) (r,p) k (d+t+2) := by
  have initial := grid_line side d (row := a) (free := f) (fun i ha hb => strip i ha (by omega))
  rw [←down, show a+d=r-1 by omega] at initial
  cases t with
  | zero =>
    have : c=p := by omega
    subst c
    have clear := lane (p+1) (by omega) (by omega)
    have last := directPark (f := f) (r := r) (p := p)
      ⟨clear.2, clear.1⟩ ⟨garage.2.2,garage.2.1⟩
    have full := joinTravel initial last
    exact ⟨_, by omega, full⟩
  | succ t =>
    have last := horizontal (f := f) (c := c) (r := r) (p := p) (h := t)
      (by omega) (fun j hc hp => lane j hc (by omega)) ⟨garage.1,garage.2.1⟩
    have full := joinTravel initial last
    rw [show d+1+(t+2) = d+t.succ+2 by omega] at full
    exact ⟨_, by omega, full⟩

#print axioms local_parking


-- 中央带变体。只要求两端分处中心两边，适用于第二个构造。
def axisCharge (n b x : Nat) := if gap (2*x) (n+1) ≤ 16*b then 16*b else 0

theorem central_axis {n b x y p : Nat}
    (across : 2*x ≤ n+1 ∧ n+1 ≤ 2*y)
    (park : gap (2*p) (n+1) ≤ 16*b) :
    gap x p + gap p y ≤ gap x y + axisCharge n b x + axisCharge n b y := by
  have hp : 2*p ≤ n+1+16*b ∧ n+1 ≤ 2*p+16*b := by
    unfold gap at park
    omega
  have ax : 2*p + axisCharge n b x ≥ 2*x := by
    unfold axisCharge gap
    split <;> omega
  have ay : 2*y + axisCharge n b y ≥ 2*p := by
    unfold axisCharge gap
    split <;> omega
  by_cases ha : p < x
  · unfold gap; omega
  by_cases hb : y < p
  · unfold gap; omega
  unfold gap; omega

theorem belt_margin {n b2 M len m : Nat}
    (size : 16384*b2 ≤ n)
    (cost : len ≤ M+1092*(n*b2)) (revbound : 8*M+n*n ≤ 8*C)
    (blocks : 256*m ≤ n*n) (radius : R+2 ≤ 6*m) :
    len+2*R < C := by
  have h := Nat.mul_le_mul_left n size
  rw [← Nat.mul_assoc, Nat.mul_comm n 16384, Nat.mul_assoc] at h
  omega

-- 每个小块以四个局部位置命名。循环只交换空格与相邻数字。
inductive Corner where
  | nw | ne | se | sw
  deriving DecidableEq
open Corner

def swap (w : Corner → Nat) (p q : Corner) : Corner → Nat :=
  fun t => if t = p then w q else if t = q then w p else w t

def sweep (w : Corner → Nat) (a : Fin 3) : Corner → Nat :=
  if a.val = 0 then w
  else if a.val = 1 then swap (swap (swap (swap w nw ne) ne se) se sw) sw nw
  else swap (swap (swap (swap w nw sw) sw se) se ne) ne nw

theorem sweep_marker (w : Corner → Nat)
    (inj : ∀ i j, w i = w j → i=j) (a b : Fin 3)
    (h : sweep w a se = sweep w b se) : a=b := by
  have e1 : w se ≠ w sw := fun eq => by cases inj _ _ eq
  have e2 : w se ≠ w ne := fun eq => by cases inj _ _ eq
  have e3 : w sw ≠ w ne := fun eq => by cases inj _ _ eq
  simp [sweep, swap] at h
  split at h <;> split at h <;> try split at h <;> try split at h
  all_goals first | omega | contradiction | exact False.elim (e1 (Eq.symm h)) |
    exact False.elim (e2 (Eq.symm h)) | exact False.elim (e3 (Eq.symm h))

-- 主路未触及小块右下角时，四步局部验证能推出整族标记判据。
theorem markers_from_sweep {m : Nat}
    {out : Code m → X} {read : Fin m → X → Nat}
    (before : Code m → Fin m → Corner → Nat)
    (det : ∀ (a b : Code m) (i : Fin m), (∀ j : Fin m, j.val < i.val → a j = b j) →
         before a i = before b i)
    (distinct : ∀ a i u v, before a i u = before a i v → u=v)
    (saved : ∀ a i, read i (out a) = sweep (before a i) (a i) se) :
    Marked out read := by
  intro a b i prior eq
  rw [saved, saved, det a b i prior] at eq
  exact sweep_marker _ (distinct b i) (a i) (b i) eq

#print axioms central_axis
#print axioms belt_margin
#print axioms markers_from_sweep


-- 宽带版两个终止不等式。b3 = b^3，两侧的预算相同。
theorem wide_margin {n b b3 M len m : Nat}
    (size : 33554432*b3 ≤ n*n) (bound : 128*b ≤ n) (hn : 5792 ≤ n)
    (cost : len ≤ M + 2000000*b3 + 4*b + 8*n)
    (gapcase : (M+n*n ≤ C+4 ∧ 16*m ≤ n*n) ∨ (8*M+n*n ≤ 8*C ∧ 256*m ≤ n*n))
    (radius : R+2 ≤ 6*m) :
    len+2*R < C := by
  have large := Nat.mul_le_mul_right n hn
  rcases gapcase with ⟨a,d⟩ | ⟨a,d⟩ <;> omega

-- n=4a 时，用中央带子序列代替整盘逆序的代数增益。
-- J 是中央带同轴的逆序数，K 是坐标置换的逆序数。
theorem central_gain {a K J moves : Nat} (ha : 8 ≤ a)
    (coord : K + 2 = 7*(a*a)+a)
    (count : J + 16*((a*a)*a) = 32*(((a*a)*a)*a)+2*(K*a))
    (cross : J + moves ≤ 4*(moves*a)) :
    8*((a*a)*a) + a*a ≤ moves := by
  have k := congrArg (fun x => x*a) coord
  dsimp at k
  simp only [Nat.add_mul,Nat.mul_assoc] at k
  have p : a ≤ a*a := Nat.le_mul_of_pos_left _ (by omega)
  -- 反设移动不足，乘以每步最多跨越的 4a−1 个位置。
  by_cases h : 8*((a*a)*a)+a*a ≤ moves
  · exact h
  · have h1 : moves + 1 ≤ 8*((a*a)*a)+a*a := by omega
    have lhs := Nat.mul_le_mul_right (4*a-1) h1
    have prod (x : Nat) : x*(4*a-1)+x=4*(x*a) := by
      rw [← Nat.mul_succ, show (4*a-1).succ=4*a from by omega, Nat.mul_left_comm]
    have p1 := prod (moves+1)
    have p2 := prod (8*((a*a)*a)+a*a)
    rw [Nat.add_mul (moves) 1 a, Nat.one_mul] at p1
    rw [Nat.add_mul (8*((a*a)*a)) (a*a) a] at p2
    simp only [Nat.mul_assoc] at count p2 cross lhs ⊢
    omega

#print axioms wide_margin
#print axioms central_gain

end PatternSearch
