-- SPDX-License-Identifier: MIT
import Init

/- 标记点保值链中的形式证明。只导入 Lean 4.8 的 Init。
   开头的真值关系、匹配收缩、去根骨架及端口投影均与具体图的大小无关。
   图的平面画法和复杂性类的算法模型仍由手工证明给出。 -/

namespace Marked

abbrev E (x y z : Bool) : Prop := x.toNat + y.toNat + z.toNat = 1

theorem zeros :
    ∀ t a b c : Bool, (E t a b ∧ E t b c ∧ E t a c) ↔
      (t = true ∧ a = false ∧ b = false ∧ c = false) := by decide

theorem dual_rail :
    ∀ x y : Bool, E x y false ↔ y = !x := by decide

theorem binary_clause :
    ∀ a b : Bool, (∃ c : Bool, E (!a) (!b) c) ↔ (a || b) = true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem clause :
    ∀ a b c : Bool, (∃ i j k u v w : Bool,
      E i j k ∧ E i (!a) u ∧ E j (!b) v ∧ E k (!c) w) ↔
      (a || b || c) = true := by decide

-- 穿越一条异或线时，上下两列外侧端口互补。中间三条连线要求相邻档同值。
theorem crossing :
    ∀ x y : Bool, (∃ a b c d : Bool, x ≠ a ∧ (!a) ≠ b ∧ (!b) ≠ c ∧
      (!c) ≠ d ∧ (!d) ≠ y) ↔ x ≠ y := by decide


-- 图 7 各横档均强制。收缩后取脚标 0,1,2 表示相邻横档间的三处竖边。
-- a,A 是左侧从下往上的入出，b,B 是右侧从上往下的入出。
-- 每点恰有一入一出。任何反向同取都会在局部闭成二圈。

def wireLocal (a A b B d₀ d₁ d₂ u₀ u₁ u₂ : Bool) : Bool :=
  (b != u₀) && (A != d₀) && (d₀ != u₁) && (u₀ != d₁) && (d₁ != u₂) &&
  (u₁ != d₂) && (d₂ != a) && (u₂ != B) && !(d₀ && u₀) && !(d₁ && u₁) && !(d₂ && u₂)

def wireGlobal (a A b B d₀ d₁ d₂ u₀ u₁ u₂ : Bool) : Bool :=
  (a != b) && (A == a) && (B == b) && (d₀ == b) && (d₁ == b) && (d₂ == b) &&
    (u₀ == a) && (u₁ == a) && (u₂ == a)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem exclusive_wire :
    ∀ a A b B d₀ d₁ d₂ u₀ u₁ u₂ : Bool,
      wireLocal a A b B d₀ d₁ d₂ u₀ u₁ u₂ = wireGlobal a A b B d₀ d₁ d₂ u₀ u₁ u₂ := by
  intro a A b B
  cases a <;> cases A <;> cases b <;> cases B <;> decide

-- 图 9(b) 从下往上每段依次有入口、出口、左下点、左上点。12 表示已离开部件。
def clauseNext (a b c : Bool) : Nat → Nat
  | 0 => if a then 2 else 1
  | 1 => 4
  | 2 => 11
  | 3 => if a then 1 else 2
  | 4 => if b then 6 else 5
  | 5 => 8
  | 6 => 3
  | 7 => if b then 5 else 6
  | 8 => if c then 10 else 9
  | 9 => 12
  | 10 => 7
  | 11 => if c then 9 else 10
  | _ => 12

def exitsAt (f : Nat → Nat) : Nat → Nat → Bool
  | 0, v => v == 12
  | k+1, v => (v != 12) && exitsAt f k (f v)

theorem clause_visit :
    ∀ a b c : Bool, exitsAt (clauseNext a b c) 12 0 = true ↔ E a b c := by decide

-- 图 14。条件依次表示平行边互斥、无孤边、没有因另一 P 及本侧 Q 均碎而孤立的星。
theorem internal_choice :
    ∀ p q u v : Bool,
    (p ≠ q ∧ (p ∨ u) ∧ (q ∨ v) ∧ (p → q ∨ u) ∧ (q → p ∨ v)) ↔
    (p ≠ q ∧ u = true ∧ v = true) := by decide

-- 图 23。禁止相邻同碎、双顶与两个链点的四圈，及每个顶点和首对链点的三圈。

def sixLocal (p q a b c d : Bool) : Bool :=
  (a || b) && (b || c) && (c || d) && (p || (a && b && c && d)) &&
    (q || (a && b && c && d)) &&
    (!(p && q) || decide (a.toNat + b.toNat + c.toNat + d.toNat ≤ 1)) &&
    !(p && a && b) && !(q && a && b)

theorem subdivision_choice :
    ∀ p q a b c d : Bool, sixLocal p q a b c d =
      ((!p) && (!q) && a && b && c && d) := by decide

-- 有向可达性及其基本性质。
inductive Walk {V : Type} (r : V → V → Prop) : V → V → Prop where
  | refl (x) : Walk r x x
  | cons {x y z} : r x y → Walk r y z → Walk r x z

variable {V : Type} {r : V → V → Prop} {a b c : V}

theorem Walk.append (p : Walk r a b) (q : Walk r b c) : Walk r a c := by
  induction p with
  | refl => exact q
  | cons e _ ih => exact .cons e (ih q)

theorem Walk.one (e : r a b) : Walk r a b := .cons e (.refl _)

def AllReach (r : V → V → Prop) := ∀ x y, Walk r x y
def Step (f : V → V) (x y : V) : Prop := f x = y
def Injective {W : Type} (f : V → W) := ∀ ⦃x y : V⦄, f x = f y → x = y

-- 每个原点由一条必选的 B→A 弧代替。lift 中 false 表示 B，true 表示 A。
def lift (f : V → V) : V × Bool → V × Bool
  | (x, false) => (x, true)
  | (x, true) => (f x, false)

theorem lift_walk {f : V → V} (p : Walk (Step f) a b) :
    Walk (Step (lift f)) (a, false) (b, false) := by
  induction p with
  | refl => exact .refl _
  | @cons x y z h _ ih =>
    change f x = y at h
    subst y
    exact .cons (y := (x, true)) rfl (.cons rfl ih)

theorem drop_walk {f : V → V} {x y : V × Bool}
    (p : Walk (Step (lift f)) x y) : Walk (Step f) x.1 y.1 := by
  induction p with
  | refl => exact .refl _
  | @cons u v w h _ ih =>
    change lift f u = v at h
    subst v
    rcases u with ⟨u, _ | _⟩
    · exact ih
    · exact .cons (y := f u) rfl ih

theorem matched_contraction (f : V → V) :
    AllReach (Step (lift f)) ↔ AllReach (Step f) := by
  constructor
  · intro h x y
    exact drop_walk (h (x, false) (y, false))
  · intro h x y
    rcases x with ⟨x, _ | _⟩ <;> rcases y with ⟨y, _ | _⟩
    · exact lift_walk (h x y)
    · exact (lift_walk (h x y)).append (.one rfl)
    · exact .cons (y := (f x, false)) rfl (lift_walk (h (f x) y))
    · exact .cons (y := (f x, false)) rfl
        ((lift_walk (h (f x) y)).append (.one rfl))


-- 指向同一根的所有路径若来自单射后继，则所有点都在同一有向圈上。
theorem cancel_walk {f : V → V} (inj : Injective f)
    (p : Walk (Step f) (f a) (f b)) : Walk (Step f) a b := by
  generalize hx : f a = x at p
  generalize hy : f b = y at p
  induction p generalizing a b with
  | refl =>
    have h : a = b := inj (hx.trans hy.symm)
    subst b
    exact .refl _
  | @cons x _ z e _ ih =>
    exact .cons (y := x) hx (ih e hy)

theorem one_orbit {f : V → V} (inj : Injective f) (root : V)
    (h : ∀ x, Walk (Step f) x root) : AllReach (Step f) := by
  intro x y
  apply (h x).append
  have w := h y
  generalize hz : root = z at w
  induction w with
  | refl v =>
    subst v
    exact .refl _
  | @cons u v z e _ ih =>
    apply cancel_walk inj
    have hv : f u = v := e
    rw [hv]
    subst z
    exact (h (f root)).append (ih rfl)

-- 选中弧由终点编号（每点恰有一条入弧）。删去根中心和叶边后的节点。
inductive Node (root : V) where
  | arc (v : V)
  | hub (v : V) (hne : v ≠ root)

variable {root : V}

-- 未碎弧点指向其终点对应的中心，中心再指向出弧点，恰覆盖剩余每条边。
inductive Parent (f : V → V) (o : V) : Node o → Node o → Prop where
  | left (v : V) (h : v ≠ o) : Parent f o (.arc v) (.hub v h)
  | right (v : V) (h : v ≠ o) : Parent f o (.hub v h) (.arc (f v))

def Undir (r : V → V → Prop) (x y : V) := r x y ∨ r y x

def RootedTree (r : V → V → Prop) (o : V) :=
  (∀ v, ¬ r o v) ∧ (∀ ⦃x y z⦄, r x y → r x z → y = z) ∧ (∀ x, Walk r x o)

theorem parent_unique {f : V → V} {x y z : Node root}
    (h : Parent f root x y) (g : Parent f root x z) : y = z := by
  cases h <;> cases g <;> rfl

theorem parent_sink {f : V → V} (v : Node root) : ¬ Parent f root (.arc root) v := by
  intro h
  cases h with
  | left _ ne => exact ne rfl

-- 在具唯一后继且根没有后继的图中，任一无向通根路径可转为指向根的有向路径。
theorem walk_sink {o : V} (sink : ∀ v, ¬ r o v)
    (unique : ∀ ⦃x y z⦄, r x y → r x z → y = z)
    (p : Walk (Undir r) a o) : Walk r a o := by
  generalize hz : o = z at p
  induction p with
  | refl => exact .refl _
  | @cons x y z edge _ ih =>
    subst z
    have q := ih rfl
    rcases edge with h | h
    · exact .cons h q
    · cases q with
      | refl => exact False.elim (sink _ h)
      | @cons _ t _ g rest =>
        have ht : x = t := unique h g
        subst t
        exact rest

-- 从原有向圈到去根骨架时，每走一步就插入一个中心。
theorem expand_to_root {f : V → V} (p : Walk (Step f) a root) :
    Walk (Parent f root) (.arc a) (.arc root) := by
  generalize hz : root = z at p
  induction p with
  | refl => subst_vars; exact .refl _
  | @cons u v w e _ ih =>
    subst w
    by_cases eq : u = root
    · subst u; subst_vars; exact .refl _
    · change f u = v at e
      subst v
      exact .cons (.left u eq) (.cons (.right u eq) (ih rfl))

def coord : Node root → V
  | .arc x => x
  | .hub x _ => x

theorem shrink_walk {f : V → V} {x y : Node root}
    (p : Walk (Parent f root) x y) : Walk (Step f) (coord x) (coord y) := by
  induction p with
  | refl => exact .refl _
  | cons e _ ih =>
    cases e with
    | left => exact ih
    | right u _ => exact .cons (y := f u) rfl ih

theorem projected_tree {f : V → V} (inj : Injective f) (o : V) :
    RootedTree (Parent f o) (.arc o) ↔ AllReach (Step f) := by
  constructor
  · rintro ⟨_, _, h⟩
    apply one_orbit inj o
    intro v
    exact shrink_walk (h (.arc v))
  · intro h
    refine ⟨parent_sink, fun _ _ _ => parent_unique, ?_⟩
    intro z
    cases z with
    | arc v => exact expand_to_root (h v o)
    | hub v ne => exact .cons (.right v ne) (expand_to_root (h (f v) o))

theorem connected_to_directed {f : V → V} (inj : Injective f) (o : V)
    (h : ∀ z, Walk (Undir (Parent f o)) z (.arc o)) :
    AllReach (Step (lift f)) := by
  apply (matched_contraction f).mpr
  apply (projected_tree inj o).mp
  exact ⟨parent_sink, fun _ _ _ => parent_unique,
    fun z => walk_sink parent_sink (fun _ _ _ => parent_unique) (h z)⟩

theorem matched_to_tree {f : V → V} (inj : Injective f) (o : V) :
    AllReach (Step (lift f)) ↔ RootedTree (Parent f o) (.arc o) :=
  (matched_contraction f).trans (projected_tree inj o).symm

-- 二入二出图按源点及局部编号为弧编号。即使两条弧同端点，编号仍不同。
abbrev Arc (V : Type) := V × Bool

structure Data (V : Type) where
  target : Arc V → V
  entering : V → Bool → Arc V
  covers : ∀ e, ∃ i, entering (target e) i = e
  correct : ∀ v i, target (entering v i) = v

def partner (e : Arc V) : Arc V := (e.1, !e.2)

def Out (keep : Arc V → Bool) :=
  ∀ v, keep (v, false) ≠ keep (v, true)
def Inp (g : Data V) (keep : Arc V → Bool) :=
  ∀ v, keep (g.entering v false) ≠ keep (g.entering v true)

-- 没有孤边与没有三圈（根处为二圈）合起来就是相反状态。
theorem pair_exclusion :
    ∀ x y : Bool, (¬(x = false ∧ y = false) ∧ ¬(x = true ∧ y = true)) ↔
      x ≠ y := by decide

variable {keep : Arc V → Bool} {g : Data V}

def chosen (k : Arc V → Bool) (v : V) : Arc V := (v, k (v, true))
def next (g : Data V) (k : Arc V → Bool) (v : V) := g.target (chosen k v)

theorem out_not (ho : Out keep) (e : Arc V) : keep (partner e) = !(keep e) := by
  obtain ⟨v, b⟩ := e
  have h := ho v
  cases b <;> simp only [partner] <;>
    cases h₁ : keep (v, false) <;> cases h₂ : keep (v, true) <;>
    simp_all

theorem chosen_true (ho : Out keep) (v : V) : keep (chosen keep v) = true := by
  have h := ho v
  unfold chosen
  cases h₁ : keep (v, false) <;> cases h₂ : keep (v, true) <;> simp_all

theorem chosen_of_true (ho : Out keep) {e : Arc V} (h : keep e = true) :
    chosen keep e.1 = e := by
  rcases e with ⟨v, b⟩
  have h' := ho v
  unfold chosen
  cases b <;> cases h₁ : keep (v, false) <;> cases h₂ : keep (v, true) <;> simp_all

theorem next_injective (ho : Out keep) (hi : Inp g keep) : Injective (next g keep) := by
  intro x y h
  change g.target (chosen keep x) = g.target (chosen keep y) at h
  obtain ⟨i, ei⟩ := g.covers (chosen keep x)
  obtain ⟨j, ej⟩ := g.covers (chosen keep y)
  rw [h] at ei
  have ux := chosen_true ho x
  have uy := chosen_true ho y
  rw [←ei] at ux
  rw [←ej] at uy
  have neq := hi (g.target (chosen keep y))
  have ij : i = j := by
    cases i <;> cases j
    · rfl
    · exact False.elim (neq (ux.trans uy.symm))
    · exact False.elim (neq (uy.trans ux.symm))
    · rfl
  subst j
  exact congrArg Prod.fst (ei.symm.trans ej)

theorem next_surjective (ho : Out keep) (hi : Inp g keep) (v : V) :
    ∃ u, next g keep u = v := by
  have pick : ∃ i, keep (g.entering v i) = true := by
    have neq := hi v
    cases h : keep (g.entering v false)
    · refine ⟨true, ?_⟩
      cases e : keep (g.entering v true)
      · exact False.elim (neq (h.trans e.symm))
      · rfl
    · exact ⟨false, h⟩
  obtain ⟨i, h⟩ := pick
  refine ⟨(g.entering v i).1, ?_⟩
  unfold next
  rw [chosen_of_true ho h]
  exact g.correct v i

variable {I : Type}

def pins (m : I → Arc V) (p : I × Bool) : Arc V :=
  if p.2 then partner (m p.1) else m p.1

theorem pins_disjoint {m : I → Arc V} (h : Injective (fun i => (m i).1)) :
    Injective (pins m) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ e
  have sources : (m i).1 = (m j).1 := by
    have q := congrArg Prod.fst e
    cases a <;> cases b <;> exact q
  have ij : i = j := h sources
  subst j
  have q := congrArg Prod.snd e
  cases a <;> cases b
  · rfl
  · change (m i).2 = !(m i).2 at q
    cases z : (m i).2 <;> simp [z] at q
  · change (!(m i).2) = (m i).2 at q
    cases z : (m i).2 <;> simp [z] at q
  · rfl

-- 同一个 keep 同时给出覆盖全部顶点的环和未碎点骨架。标记第一端碎表示真。
def HasCycle (g : Data V) (m : I → Arc V) (x : I → Bool) :=
  ∃ k, Out k ∧ Inp g k ∧ (∀ i, k (m i) = !(x i)) ∧
    AllReach (Step (lift (next g k)))

def HasSkeleton (g : Data V) (m : I → Arc V) (x : I → Bool) (o : V) :=
  ∃ k, Out k ∧ Inp g k ∧ (∀ i, k (m i) = !(x i) ∧ k (partner (m i)) = x i) ∧
    RootedTree (Parent (next g k) o) (.arc o)

theorem terminal_projection (g : Data V) (m : I → Arc V) (x : I → Bool) (o : V) :
    HasCycle g m x ↔ HasSkeleton g m x o := by
  constructor
  · rintro ⟨k, ho, hi, hv, cyc⟩
    refine ⟨k, ho, hi, ?_, (matched_to_tree (next_injective ho hi) o).mp cyc⟩
    intro i
    refine ⟨hv i, ?_⟩
    rw [out_not ho, hv i]
    simp
  · rintro ⟨k, ho, hi, hv, tree⟩
    exact ⟨k, ho, hi, fun i => (hv i).1, (matched_to_tree (next_injective ho hi) o).mpr tree⟩

-- 给出一位保底信号时，直接由原命题导出所有模式的等价性。
theorem guard_iff {X Y : Type} (C : X → Y → Prop) (check : X → Bool) :
    (∀ x, ∃ y, C x y) ↔ (∀ x b, ∃ y, b ≠ check x ∨ C x y) := by
  constructor
  · intro h x b
    obtain ⟨y, hy⟩ := h x
    exact ⟨y, Or.inr hy⟩
  · intro h x
    obtain ⟨y, hy⟩ := h x (check x)
    exact ⟨y, hy.resolve_left (fun ne => ne rfl)⟩

end Marked

#print axioms Marked.zeros
#print axioms Marked.dual_rail
#print axioms Marked.binary_clause
#print axioms Marked.clause
#print axioms Marked.crossing
#print axioms Marked.exclusive_wire
#print axioms Marked.clause_visit
#print axioms Marked.internal_choice
#print axioms Marked.subdivision_choice
#print axioms Marked.matched_contraction
#print axioms Marked.pair_exclusion
#print axioms Marked.connected_to_directed
#print axioms Marked.matched_to_tree
#print axioms Marked.next_injective
#print axioms Marked.next_surjective
#print axioms Marked.pins_disjoint
#print axioms Marked.terminal_projection
#print axioms Marked.guard_iff
