-- SPDX-License-Identifier: MIT
-- 四向交口下界。从每个割都能跨越恢复接入树，不预设树形顺序。
import Init
namespace Junction
abbrev Tubes := List Nat
def distinct : Tubes → Prop
  | [] => True
  | a :: l => a ∉ l ∧ distinct l
def within (a b : Tubes) := ∀ x, x ∈ a → x ∈ b
def dropId (x : Nat) : Tubes → Tubes
  | [] => []
  | y::ys => if x = y then ys else y :: dropId x ys

theorem drop_spec {x : Nat} {l : Tubes} (h : distinct l) :
    distinct (dropId x l) ∧
    (∀ a, a ∈ dropId x l ↔ a ∈ l ∧ a ≠ x) ∧
    (dropId x l).length + (if x ∈ l then 1 else 0) = l.length := by
  induction l with
  | nil => simp [dropId, distinct]
  | cons y ys ih =>
    obtain ⟨hy,hs⟩ := h
    by_cases e : x = y
    · subst y
      simp only [dropId, if_pos rfl, List.mem_cons, List.length_cons]
      refine ⟨hs, ?_, by simp⟩
      intro a
      constructor
      · exact fun ha => ⟨.inr ha, fun he => hy (he ▸ ha)⟩
      · rintro ⟨ha,ne⟩
        exact ha.resolve_left ne
    · obtain ⟨hd,hm,hl⟩ := ih hs
      simp only [dropId, if_neg e, distinct, List.mem_cons, List.length_cons]
      refine ⟨⟨fun z => hy ((hm y).mp z).1,hd⟩, ?_, ?_⟩
      · intro a
        rw [hm]
        by_cases ha : a = y
        · subst a
          simp [Ne.symm e]
        · simp [ha]
      · simp only [e, false_or]
        omega

def unvisited : Tubes → Tubes → Tubes
  | u, [] => u
  | u, x :: xs => unvisited (dropId x u) xs

theorem removal {u l : Tubes} (hu : distinct u) :
    distinct (unvisited u l) ∧
    (∀ a, a ∈ unvisited u l ↔ a ∈ u ∧ a ∉ l) ∧
    u.length ≤ (unvisited u l).length + l.length ∧
    ((∃ x, x ∈ l ∧ x ∉ u) → u.length < (unvisited u l).length + l.length) := by
  induction l generalizing u with
  | nil => simp [unvisited, hu]
  | cons x xs ih =>
    obtain ⟨hd,hm,hl⟩ := drop_spec (x := x) hu
    obtain ⟨h1,h2,h3,h4⟩ := ih hd
    simp only [unvisited, List.length_cons]
    refine ⟨h1, ?_, by split at hl <;> omega, ?_⟩
    · intro a
      simp only [h2, hm, List.mem_cons, not_or]
      exact and_assoc
    · rintro ⟨a,ha,ne⟩
      by_cases hx : x ∈ u
      · have hx' : a ∈ xs := (List.mem_cons.mp ha).resolve_left
          (fun he => ne (he.symm ▸ hx))
        have h := h4 ⟨a,hx',fun h => ne ((hm a).mp h).1⟩
        rw [if_pos hx] at hl
        omega
      · rw [if_neg hx] at hl
        omega

structure Gap where
  arms : Tubes
  size : Nat
abbrev Gaps := List Gap
def charge : Gaps → Nat
  | [] => 0
  | c::cs => c.size + charge cs

def crossing (u : Tubes) (c : Gap) :=
  (∃ x, x ∈ c.arms ∧ x ∈ u) ∧ (∃ y, y ∈ c.arms ∧ y ∉ u)

-- u 初始为除根外的全体管。下式是从根能达全体管的割判据。
def linked (u : Tubes) (cs : Gaps) :=
  ∀ s, within s u → s ≠ [] → ∃ c, c ∈ cs ∧ crossing s c

theorem take_one {cs : Gaps} {c : Gap} (mem : c ∈ cs) :
    ∃ rest : Gaps, rest.length + 1 = cs.length ∧ charge cs = c.size + charge rest ∧
    (∀ a, a ∈ cs ↔ a = c ∨ a ∈ rest) := by
  induction cs with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl | hm
    · exact ⟨xs, rfl, rfl, fun _ => List.mem_cons⟩
    · obtain ⟨r, h1, h2, h3⟩ := ih hm
      refine ⟨x::r, ?_, ?_, ?_⟩
      · simp only [List.length_cons]; omega
      · simp only [charge, h2]; omega
      · intro a
        simp only [List.mem_cons, h3]
        exact or_left_comm

theorem linked_after {u : Tubes} {cs r : Gaps} {c : Gap}
    (du : distinct u) (h : linked u cs)
    (del : ∀ a, a ∈ cs ↔ a = c ∨ a ∈ r) :
    linked (unvisited u c.arms) r := by
  intro v sub ne
  have hv := (removal (l := c.arms) du).2.1
  obtain ⟨b,hb,hx⟩ := h v (fun a ha => ((hv a).mp (sub _ ha)).1) ne
  refine ⟨b, ?_, hx⟩
  rcases (del b).mp hb with e | hr
  · subst b
    obtain ⟨x,hc,hv'⟩ := hx.1
    exact False.elim (((hv x).mp (sub _ hv')).2 hc)
  · exact hr

-- 所有允许的四向交口。v 是原图点编号，legs v 是四条关联管的集合。
structure Net where
  legs : Nat → Tubes
  weight : Nat → Nat

def toll (g : Net) : List Nat → Nat
  | [] => 0
  | v::vs => g.weight v + toll g vs

def rated (g : Net) (B W : Nat) (c : Gap) :=
  0 < c.size ∧
  (2 ≤ c.arms.length →
   (∃ v, c.arms = g.legs v ∧ c.arms.length = 4 ∧ B + g.weight v ≤ c.size)
    ∨ B * (c.arms.length-1) + 3*(W+1) ≤ 3*c.size)

theorem local_rate {g : Net} {D W : Nat} {c : Gap}
    (sep : 3*(W+1)+6 ≤ 4*D) (pos : 0 < c.size)
    (kind : 2 ≤ c.arms.length →
     (c.arms.length = 2 ∧ 8*D-7 ≤ c.size) ∨
     (c.arms.length = 3 ∧ 12*D-8 ≤ c.size) ∨
     (∃ v, c.arms = g.legs v ∧ c.arms.length = 4 ∧ 16*D-9+g.weight v ≤ c.size)) :
    rated g (16*D-9) W c := by
  refine ⟨pos,fun h => ?_⟩
  rcases kind h with ⟨a,b⟩ | ⟨a,b⟩ | hc
  · right; rw [a]; simp; omega
  · right; rw [a]; simp; omega
  · exact .inl hc

-- 第一条管当根。每一步把一个四向交口接在一条旧管上，新添三条管。
inductive Tree (g : Net) : Tubes → List Nat → Prop
  | done : Tree g [] []
  | grow {v : Nat} {u : Tubes} {vs : List Nat} :
    (g.legs v).length = 4 →
    (∃ y, y ∈ g.legs v ∧ y ∉ u) →
    u.length = (unvisited u (g.legs v)).length + 3 →
    Tree g (unvisited u (g.legs v)) vs →
    Tree g u (v :: vs)

theorem Tree.count {g : Net} {u : Tubes} {vs : List Nat}
    (h : Tree g u vs) : u.length = 3*vs.length := by
  induction h with
  | done => rfl
  | grow _ _ _ _ ih => simp only [List.length_cons]; omega

-- 一个割的跨越要么是合格的新交口，要么耗尽全部可变费用并至少多一格。
theorem rate_step {g : Net} {B W : Nat} {c : Gap} {u : Tubes}
    (scale : 3*(W+1) ≤ B) (du : distinct u)
    (cross : crossing u c) (pay : rated g B W c) :
    (∃ v, c.arms = g.legs v ∧ c.arms.length = 4 ∧
      u.length = (unvisited u c.arms).length + 3 ∧ B + g.weight v ≤ c.size)
     ∨ B * u.length + 3*(W+1) ≤ 3*c.size + B * (unvisited u c.arms).length := by
  have hx := (removal (l := c.arms) du).2.2.2 cross.2
  have atleast : 2 ≤ c.arms.length := by
    obtain ⟨a,ha,hu⟩ := cross.1
    obtain ⟨b,hb,hv⟩ := cross.2
    cases he : c.arms with
    | nil => rw [he] at ha; contradiction
    | cons x xs =>
      cases xs with
      | nil =>
        simp [he] at ha hb
        exact False.elim (hv ((ha.trans hb.symm) ▸ hu))
      | cons => simp
  rcases pay.2 atleast with ⟨v,hv,hl,hp⟩ | bad
  · by_cases ok : u.length = (unvisited u c.arms).length + 3
    · exact .inl ⟨v,hv,hl,ok,hp⟩
    right
    have le := Nat.mul_le_mul_left B (show u.length ≤
        (unvisited u c.arms).length + 2 by omega)
    rw [Nat.mul_add, Nat.mul_two] at le
    omega
  · right
    have le := Nat.mul_le_mul_left B (show u.length ≤
        (unvisited u c.arms).length + (c.arms.length-1) by omega)
    rw [Nat.mul_add] at le
    omega

-- rest 保存未用于接入的所有分量。后续可把它单独用于错向开关的罚分。
inductive Extract (g : Net) (B : Nat) : Tubes → Gaps → List Nat → Gaps → Prop
  | stop {cs} : Extract g B [] cs [] cs
  | add {u cs c rs v vs rest} :
      c ∈ cs → (∀ a, a ∈ cs ↔ a = c ∨ a ∈ rs) →
      charge cs = c.size + charge rs →
      crossing u c → c.arms = g.legs v → c.arms.length = 4 →
      u.length = (unvisited u c.arms).length + 3 →
      B + g.weight v ≤ c.size →
      Extract g B (unvisited u c.arms) rs vs rest →
      Extract g B u cs (v::vs) rest

theorem Extract.tree {g B u cs vs rest} (h : Extract g B u cs vs rest) :
    Tree g u vs ∧ B*u.length + 3*(toll g vs + charge rest) ≤ 3*charge cs := by
  induction h with
  | stop => simp [Tree.done, toll]
  | @add u cs c rs v vs rest _ _ sum cross he hl count cost _ ih =>
    obtain ⟨tree,ineq⟩ := ih
    constructor
    · apply Tree.grow
      · rwa [← he]
      · rw [← he]; exact cross.2
      · rwa [← he]
      · rwa [← he]
    · rw [count,Nat.mul_add,toll]
      omega

theorem extract_aux {g : Net} {B W k : Nat}
    (scale : 3*(W+1) ≤ B) (u : Tubes) (cs : Gaps)
    (num : cs.length ≤ k) (du : distinct u) (link : linked u cs)
    (pay : ∀ c, c ∈ cs → rated g B W c) :
    (∃ vs rest, Extract g B u cs vs rest) ∨ B*u.length + 3*(W+1) ≤ 3*charge cs := by
  induction k generalizing u cs with
  | zero =>
    by_cases h : u = []
    · subst u; exact .inl ⟨[],cs,.stop⟩
    obtain ⟨c,hc,_⟩ := link u (fun _ a => a) h
    obtain ⟨r,l,_⟩ := take_one hc
    omega
  | succ k ih =>
    by_cases h : u = []
    · subst u; exact .inl ⟨[],cs,.stop⟩
    obtain ⟨c,hc,cr⟩ := link u (fun _ a => a) h
    obtain ⟨r,l,sm,del⟩ := take_one hc
    have du' := (removal (l := c.arms) du).1
    have link' := linked_after du link del
    have sub := ih (unvisited u c.arms) r (by omega) du' link'
        (fun a ha => pay a ((del a).mpr (.inr ha)))
    rcases rate_step scale du cr (pay _ hc) with ⟨v,he,hl,n,p⟩ | high
    · rcases sub with ⟨vs,rest,hx⟩ | high'
      · exact .inl ⟨v::vs,rest,.add hc del sm cr he hl n p hx⟩
      · right
        rw [n,Nat.mul_add]
        omega
    · right
      rcases sub with ⟨vs,rest,hx⟩ | high'
      · have hh := hx.tree.2
        omega
      · omega

-- 一切不超过保底上界的实走都恢复出树。常数基费 base 包含全部局部块。
theorem recover {g : Net} {B W t base steps : Nat} {u : Tubes} {cs : Gaps}
    (scale : 3*(W+1) ≤ B) (num : u.length = 3*t)
    (du : distinct u) (link : linked u cs)
    (pay : ∀ c, c ∈ cs → rated g B W c)
    (bill : base + 2*charge cs ≤ steps)
    (budget : steps ≤ base + 2*(B*t+W)) :
    ∃ vs rest, Extract g B u cs vs rest ∧ Tree g u vs ∧ vs.length = t ∧
      base + 2*(B*t + toll g vs + charge rest) ≤ steps := by
  rcases extract_aux scale u cs (Nat.le_refl cs.length) du link pay with
      ⟨vs,rest,e⟩ | bad
  · obtain ⟨tr,ineq⟩ := e.tree
    have count := tr.count
    rw [num, Nat.mul_left_comm B 3 t] at ineq
    exact ⟨vs,rest,e,tr,by omega,by omega⟩
  · rw [num,Nat.mul_left_comm B 3 t] at bad
    omega

-- 图论下界与一条构造路径配合，就能排除全部更短的合法路径。
theorem exact_lower {g : Net} {B W t base steps best : Nat} {u : Tubes} {cs : Gaps}
    (scale : 3*(W+1) ≤ B) (num : u.length = 3*t)
    (du : distinct u) (link : linked u cs)
    (pay : ∀ c, c ∈ cs → rated g B W c)
    (bill : base + 2*charge cs ≤ steps)
    (bd : best ≤ W) (opt : ∀ vs, Tree g u vs → best ≤ toll g vs) :
    base + 2*(B*t + best) ≤ steps := by
  by_cases hb : steps ≤ base + 2*(B*t+W)
  · obtain ⟨vs,rest,_,tr,_,lower⟩ := recover scale num du link pay bill hb
    have h := opt vs tr
    omega
  · omega

#print axioms Junction.linked_after
#print axioms Junction.local_rate
#print axioms Junction.rate_step
#print axioms Junction.recover
#print axioms Junction.exact_lower

end Junction
