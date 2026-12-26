-- SPDX-License-Identifier: MIT
-- 只使用 Lean 4.8 的 Init。空格路线由有向共边步组成。
-- 证明的核心是从父路线的任意停靠格插入一次往返及一棵子树。
import Init

namespace Weave

variable {C : Type}

abbrev Step (C : Type) := C × C
abbrev Word (C : Type) := List (Step C)

structure Triple (C : Type) where
  x : C
  y : C
  z : C

def clear (v : C) (t : Triple C) : Prop :=
  v ≠ t.x ∧ v ≠ t.y ∧ v ≠ t.z

def apart (e : Step C) (t : Triple C) : Prop := clear e.1 t ∧ clear e.2 t

-- 一棵子树最终只改变其三循环的支撑。父路线后缀和桥边必须避开它们。
def avoids (p : Word C) (ts : List (Triple C)) : Prop :=
  ∀ e, e ∈ p → ∀ t, t ∈ ts → apart e t

inductive Walk (adj : C → C → Prop) : C → C → Word C → Prop where
  | nil {a} : Walk adj a a []
  | cons {a b c p} : adj a b → Walk adj b c p → Walk adj a c ((a,b) :: p)

theorem Walk.append {adj : C → C → Prop} {a b c p q}
    (h : Walk adj a b p) (g : Walk adj b c q) : Walk adj a c (p ++ q) := by
  induction h with
  | nil => exact g
  | cons e _ ih => exact Walk.cons e (ih g)

variable [DecidableEq C]

-- pull 取终盘某一格的数字来自哪个初盘格。路线次序对应函数的复合次序。
def exchange (a b v : C) : C :=
  if v = a then b else if v = b then a else v

def pull : Word C → C → C
  | [], v => v
  | (a,b) :: p, v => exchange a b (pull p v)

def rotate (t : Triple C) (v : C) : C :=
  if v = t.x then t.y else if v = t.y then t.z else if v = t.z then t.x else v

def planned : List (Triple C) → C → C
  | [], v => v
  | t :: ts, v => rotate t (planned ts v)

theorem pull_append (p q : Word C) (v : C) :
    pull (p ++ q) v = pull p (pull q v) := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    rcases e with ⟨a,b⟩
    exact congrArg (exchange a b) ih

theorem planned_append (p q : List (Triple C)) (v : C) :
    planned (p ++ q) v = planned p (planned q v) := by
  induction p with
  | nil => rfl
  | cons e p ih => exact congrArg (rotate e) ih

theorem exchange_inverse (a b v : C) :
    exchange a b (exchange b a v) = v := by
  by_cases h : v = b
  · subst v; simp [exchange]
  by_cases k : v = a
  · subst v; simp [exchange, h, Ne.symm h]
  simp [exchange, h, k]

theorem commute_one {a b : C} {t : Triple C} (h : apart (a,b) t) (v : C) :
    exchange a b (rotate t v) = rotate t (exchange a b v) := by
  rcases h with ⟨⟨ax, ay, az⟩, ⟨bx, by', bz⟩⟩
  change a ≠ t.x at ax
  change a ≠ t.y at ay
  change a ≠ t.z at az
  change b ≠ t.x at bx
  change b ≠ t.y at by'
  change b ≠ t.z at bz
  by_cases u : v = a
  · subst v; simp [exchange, rotate, ax, ay, az, bx, by', bz]
  by_cases w : v = b
  · subst v; simp [exchange, rotate, u, ax, ay, az, bx, by', bz]
  by_cases i : v = t.x
  · subst v; simp [exchange, rotate, u, w, Ne.symm ay, Ne.symm by']
  by_cases j : v = t.y
  · subst v; simp [exchange, rotate, u, w, i, Ne.symm az, Ne.symm bz]
  by_cases k : v = t.z
  · subst v; simp [exchange, rotate, u, w, i, j, Ne.symm ax, Ne.symm bx]
  simp [exchange, rotate, u, w, i, j, k]

theorem commute_many {a b : C} {ts : List (Triple C)}
    (h : ∀ t, t ∈ ts → apart (a,b) t) (v : C) :
    exchange a b (planned ts v) = planned ts (exchange a b v) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [planned]
    rw [commute_one (h t (List.mem_cons.mpr (.inl rfl)))]
    rw [ih (fun r hr => h r (List.mem_cons.mpr (.inr hr)))]

theorem commute_path {p : Word C} {ts : List (Triple C)}
    (h : avoids p ts) (v : C) : pull p (planned ts v) = planned ts (pull p v) := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    rcases e with ⟨a,b⟩
    simp only [pull]
    rw [ih (fun r hr => h r (List.mem_cons.mpr (.inr hr)))]
    exact commute_many (h (a,b) (List.mem_cons.mpr (.inl rfl))) _

-- 以 a 为门的四步闭路只转动另外三枚数字。
theorem spinTrail {a x y z : C} (ax : a ≠ x) (ay : a ≠ y) (az : a ≠ z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (v : C) :
    pull [(a,x),(x,y),(y,z),(z,a)] v = rotate ⟨x,y,z⟩ v := by
  by_cases h : v = a
  · subst v; simp [pull, exchange, rotate, ax, ay, az, Ne.symm az, Ne.symm yz, Ne.symm xy]
  by_cases i : v = x
  · subst v; simp [pull, exchange, rotate, h, xy, xz, Ne.symm ay, Ne.symm xy]
  by_cases j : v = y
  · subst v; simp [pull, exchange, rotate, h, i, yz, Ne.symm xz, Ne.symm yz, Ne.symm az]
  by_cases k : v = z
  · subst v; simp [pull, exchange, rotate, h, i, j, ax, ay, az]
  simp [pull, exchange, rotate, h, i, j, k]

-- 周长六步的 2×3 端帽循环五个位置，其置换可写成两个三循环的复合。
-- 中间用于分解置换的公共格 z 不要求多走任何一步。
theorem spin_six {a x y z u w : C} (ax : a ≠ x) (ay : a ≠ y) (az : a ≠ z)
    (au : a ≠ u) (aw : a ≠ w) (xy : x ≠ y) (xz : x ≠ z) (xu : x ≠ u)
    (xw : x ≠ w) (yz : y ≠ z) (yu : y ≠ u) (yw : y ≠ w)
    (zu : z ≠ u) (zw : z ≠ w) (uw : u ≠ w) (v : C) :
    pull [(a,x),(x,y),(y,z),(z,u),(u,w),(w,a)] v =
      planned [⟨x,y,z⟩,⟨z,u,w⟩] v := by
  by_cases h : v = a
  · subst v; simp [pull, exchange, rotate, planned, ax, ay, az, au, aw,
      Ne.symm aw, Ne.symm uw, Ne.symm zu, Ne.symm yz, Ne.symm xy]
  by_cases i : v = x
  · subst v; simp [pull, exchange, rotate, planned, h, xy, xz, xu, xw, Ne.symm ay, Ne.symm xy]
  by_cases j : v = y
  · subst v; simp [pull, exchange, rotate, planned, h, i, yz, yu, yw,
      Ne.symm xz, Ne.symm yz, Ne.symm az]
  by_cases k : v = z
  · subst v; simp [pull, exchange, rotate, planned, h, i, j, zu, zw,
      Ne.symm au, Ne.symm xu, Ne.symm yu, Ne.symm zu]
  by_cases l : v = u
  · subst v; simp [pull, exchange, rotate, planned, h, i, j, k, uw,
      Ne.symm aw, Ne.symm xw, Ne.symm yw, Ne.symm zw, Ne.symm uw]
  by_cases m : v = w
  · subst v; simp [pull, exchange, rotate, planned, h, i, j, k, l,
      ax, ay, az, au, aw, Ne.symm xz, Ne.symm yz]
  simp [pull, exchange, rotate, planned, h, i, j, k, l, m]

-- graft 的两端是父路线的某一停靠格 a 和子单元的门 b。
def insert (l : Word C) (a b : C) (child r : Word C) : Word C :=
  l ++ ((a,b) :: (child ++ ((b,a) :: r)))

theorem substitution {l r child : Word C} {a b : C}
    {ts us : List (Triple C)} (parent : ∀ v, pull (l ++ r) v = planned ts v)
    (part : ∀ v, pull child v = planned us v)
    (bridge : ∀ t, t ∈ us → apart (a,b) t) (tail : avoids r us) (v : C) :
    pull (insert l a b child r) v = planned (ts ++ us) v := by
  simp only [insert, pull_append, pull, planned_append]
  rw [part, commute_many bridge, exchange_inverse, ← commute_path tail]
  exact (pull_append l r _).symm.trans (parent _)

-- 记录可用此方式从单格、单块构造的闭路，末三个参数分别是方块、长方块和单格数。
inductive TreeWalk (adj : C → C → Prop) :
    C → Word C → List (Triple C) → Nat → Nat → Nat → Prop where
  | point {a} : TreeWalk adj a [] [] 0 0 1
  | square {a x y z} :
    adj a x → adj x y → adj y z → adj z a →
    a ≠ x → a ≠ y → a ≠ z → x ≠ y → x ≠ z → y ≠ z →
    TreeWalk adj a [(a,x),(x,y),(y,z),(z,a)] [⟨x,y,z⟩] 1 0 0
  | rectangle {a x y z u w} :
    adj a x → adj x y → adj y z → adj z u → adj u w → adj w a →
    a ≠ x → a ≠ y → a ≠ z → a ≠ u → a ≠ w →
    x ≠ y → x ≠ z → x ≠ u → x ≠ w → y ≠ z → y ≠ u → y ≠ w →
    z ≠ u → z ≠ w → u ≠ w →
    TreeWalk adj a [(a,x),(x,y),(y,z),(z,u),(u,w),(w,a)]
      [⟨x,y,z⟩,⟨z,u,w⟩] 0 1 0
  | graft {root l r a b child ts us f g j k h m} :
    TreeWalk adj root (l ++ r) ts f g h → TreeWalk adj b child us j k m →
    Walk adj root a l → Walk adj a root r → adj a b → adj b a →
    (∀ t, t ∈ us → apart (a,b) t) → avoids r us →
    TreeWalk adj root (insert l a b child r) (ts ++ us) (f+j) (g+k) (h+m)

theorem exact_tree {adj : C → C → Prop} {root p ts f g h}
    (tree : TreeWalk adj root p ts f g h) :
    Walk adj root root p ∧ (∀ v, pull p v = planned ts v) ∧
      p.length + 2 = 6 * f + 8 * g + 2 * h := by
  induction tree with
  | point => exact ⟨.nil, fun _ => rfl, rfl⟩
  | square e f g j ax ay az xy xz yz =>
    exact ⟨.cons e (.cons f (.cons g (.cons j .nil))), spinTrail ax ay az xy xz yz, rfl⟩
  | rectangle e f g j k l ax ay az au aw xy xz xu xw yz yu yw zu zw uw =>
    exact ⟨.cons e (.cons f (.cons g (.cons j (.cons k (.cons l .nil))))),
      spin_six ax ay az au aw xy xz xu xw yz yu yw zu zw uw, rfl⟩
  | graft _ _ pre post fwd rev bridge tail par sub =>
    refine ⟨pre.append (.cons fwd (sub.1.append (.cons rev post))),
            substitution par.2.1 sub.2.1 bridge tail, ?_⟩
    have hp := par.2.2
    have hs := sub.2.2
    simp only [insert, List.length_append, List.length_cons] at hp hs ⊢
    omega

-- 走法倒放即把由目标盘构造的初盘重新解回去。
def undo : Word C → Word C
  | [] => []
  | (a,b) :: p => undo p ++ [(b,a)]

theorem undo_length (p : Word C) : (undo p).length = p.length := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    cases e
    simp [undo, ih]

theorem undo_legality {adj : C → C → Prop} (sym : ∀ x y, adj x y → adj y x)
    {a b : C} {p} (h : Walk adj a b p) : Walk adj b a (undo p) := by
  induction h with
  | nil => exact .nil
  | cons f _ ih =>
    rw [undo]
    exact ih.append (.cons (sym _ _ f) .nil)

theorem inverse (p : Word C) (v : C) : pull p (pull (undo p) v) = v := by
  induction p generalizing v with
  | nil => rfl
  | cons e p ih =>
    cases e
    simp only [undo, pull_append, pull, ih, exchange_inverse]

theorem solve {adj : C → C → Prop} (sym : ∀ x y, adj x y → adj y x)
    {root p ts f g h} (tree : TreeWalk adj root p ts f g h) :
    Walk adj root root (undo p) ∧ (∀ v, planned ts (pull (undo p) v) = v) ∧
      (undo p).length + 2 = 6 * f + 8 * g + 2 * h := by
  obtain ⟨hw, hp, hn⟩ := exact_tree tree
  exact ⟨undo_legality sym hw, fun v => (hp _).symm.trans (inverse p v),
         by rw [undo_length, hn]⟩

-- 搜索界使用的半径不等式。a 为已走的最短距离，p 为确证最优性的势，
-- h 为基准启发值。两个不等式分别来自 p、h 沿路径每步变化至多一。
theorem gap_ball {a p h p₀ h₀ : Nat}
    (pot : p₀ ≤ p + a) (heur : h ≤ h₀ + a) (slack : h₀ + 2*a < p₀) :
    a + h < p₀ ∧ h < p := by omega

-- T 个方块中任选前 k 个，往返长度至多 6k−2，若 6k≤T 就仍在严格界内。
theorem square_chain_gap {T k a p h : Nat}
    (fit : 6*k ≤ T) (dist : a + 2 ≤ 6*k)
    (pot : 6*T ≤ p + a + 2) (heur : h ≤ 4*T + a) :
    a + h < 6*T - 2 ∧ h < p := by
  exact gap_ball (p₀ := 6*T - 2) (h₀ := 4*T) (by omega) heur (by omega)

-- 加强计数。正转、逆转、原样通行分别有 f、b、i 个块。
-- 每个逆转使曼哈顿总和再减四，原样通行只付至多两步的块内往返。
theorem trit_gap {T f b i a p h : Nat}
    (fit : 2*(f+b+i) < T) (balanced : f ≤ b)
    (dist : a + 2 ≤ 6*(f+b) + 4*i) (potential : 6*T ≤ p + a + 2)
    (manhattan : h + 4*b = 4*T) :
    a + h < 6*T - 2 ∧ h < p := by omega

#print axioms Weave.exact_tree
#print axioms Weave.solve
#print axioms Weave.square_chain_gap
#print axioms Weave.trit_gap
end Weave
