-- SPDX-License-Identifier: MIT
import GridBoard

/-!
上游唯一公共材料表。头块自动生成，余块来自各管素材。
给定每个方块的管号与按管索引的中心开关，管位函数、实际棋盘、标记、远侧均由定义计算。
-/
namespace Grid
open TileCharge Physical Coarse

structure Raw where
  M : Nat
  bias : Nat
  t : Nat
  P : Nat
  Q : Bool → Nat
  rest : Junction.Tubes
  g : Junction.Net
  drawing : Drawing
  size : Scale
  body : List Mark
  owner : Mark → Nat
  post : Nat → Option Post

namespace Raw
def tip (r : Raw) (i : Bool) := 1900*(r.M+1) + if i then r.bias else 0
def heads (r : Raw) (i : Bool) := Upper.Corner.head (r.tip i) i
def marks (r : Raw) := [(r.heads false).U,(r.heads false).N,(r.heads true).U,
  (r.heads true).N] ++ r.body
def tube (r : Raw) := assign r.owner r.marks
def paint (r : Raw) {n : Nat} (β : Pos n) := board β r.marks

def switches (r : Raw) : Switches where
  pipe := r.owner
  active m := match r.post (r.owner m) with
    | none => false
    | some u => decide (m.lo = u.pivot r.size)
  want m := match r.post (r.owner m) with
    | none => 0
    | some u => u.Wanted
  far m x := match r.post (r.owner m) with
    | none => False
    | some u => r.tube x = some (r.owner m) ∧
        ∃ p q, r.drawing.At p q (r.owner m) ∧ r.size.Fits p q x ∧ u.Half r.size p q x

def plan (r : Raw) : RootPlan :=
  ⟨r.M,r.bias,r.t,r.P,r.Q,r.rest,r.g,r.tube,inCorner r.size,r.heads,r.body,r.switches⟩

-- 上游按实格小块登记一条所在边。条件只限中桥的两列，
-- 由两个叶块、桥块与直线管身的坐标公式检查。
def Stamped (r : Raw) (j : Nat) (x : Cell) :=
  ∃ p q, r.drawing.At p q j ∧ Ink r.drawing r.plan r.size p q x ∧
    (∀ u, r.post j = some u → p = u.cut.low → q = u.cut.high → u.Section r.size x)

-- 完全静态的源数据，未包含任何解、割费用、门或接入结论。
structure Ready (r : Raw) (n : Nat) : Prop where
  drawing : Valid r.drawing r.P r.Q r.g
  bias : r.bias ≤ 1
  total : r.plan.ids.length = 3*r.t+2
  distinct : Junction.distinct r.plan.ids
  room : (r.plan.allowance : Int)+100 ≤ r.size.R
  leaves : ∀ i m, m ∈ Upper.Corner.leaves (r.tip i) i → m ∈ r.body
  unique : Unique (coverList r.marks)
  fit : ∀ m, m ∈ r.marks → ∀ x, x ∈ m.labels → Upper.On n x
  assigned : ∀ m, m ∈ r.marks → r.owner m ∈ r.plan.ids
  present : ∀ j, j ∈ r.plan.ids → ∃ m, m ∈ r.marks ∧ r.owner m = j
  origin : ∀ m, m ∈ r.marks → ∀ x, x ∈ m.labels → r.Stamped (r.owner m) x
  code : ∀ j u, r.post j = some u → j ∈ r.rest ∧ Divides r.drawing j u.cut ∧
    u.Internal r.size ∧ u.bridge r.size ∈ r.body

variable {r : Raw} {n : Nat} {m : Mark} {j : Nat} {u : Post} {x : Cell}

theorem Ready.stock (h : r.Ready n) : Stock r.plan := by
  refine ⟨fun _ => rfl,h.leaves,?_⟩
  intro m hm x hx
  have tag : r.plan.tube x = some (r.owner m) := assign_here h.unique hm hx r.owner
  exact fun ne => by rw [tag] at ne; contradiction

theorem Ready.print (h : r.Ready n) : Print r.drawing r.plan r.size := by
  refine ⟨h.drawing,h.bias,h.distinct,h.room,?_,rfl⟩
  intro x j tx
  obtain ⟨m,hm,hx,eq⟩ := assign_member tx
  obtain ⟨p,q,edge,ink,_⟩ := h.origin m hm _ hx
  exact ⟨p,q,eq ▸ edge,ink⟩

theorem Ready.active (h : r.Ready n) (hm : m ∈ r.body) (onb : r.switches.active m = true) :
    ∃ u, r.post (r.owner m) = some u ∧ m = u.bridge r.size := by
  cases p : r.post (r.owner m) with
  | none => simp [switches,p] at onb
  | some u =>
    simp [switches,p] at onb
    have move : (u.bridge r.size).lo = m.lo := (u.bridge_lo _).trans onb.symm
    have center := (h.code _ _ p).2.2.2
    have here (q : Mark) : q.lo ∈ q.labels := by
      rw [← Mark.cover]
      simp [Inside,Mark.rect] <;> omega
    have l := lookup_hit h.unique (RootPlan.body_in (d := r.plan) hm) (here m)
    have v := lookup_hit h.unique (RootPlan.body_in (d := r.plan) center) (here _)
    rw [move] at v
    exact ⟨u,rfl,Option.some.inj (l.symm.trans v)⟩

theorem wanted (h : r.post (r.owner m) = some u) : r.switches.want m = u.Wanted := by
  simp [switches,h]

theorem far (h : r.post (r.owner m) = some u) :
    r.switches.far m x ↔ u.Far r.drawing r.plan r.size (r.owner m) x := by
  simp only [switches,h]
  rfl

theorem Ready.off (h : r.Ready n) (hm : m ∈ r.body) (onb : r.switches.active m = true) :
    r.owner m ≠ r.P ∧ ∀ i, r.owner m ≠ r.Q i := by
  obtain ⟨u,has,_⟩ := h.active hm onb
  have rest := (h.code _ _ has).1
  have dp : Junction.distinct (r.P::r.Q false::r.Q true::r.rest) := h.distinct
  simp only [Junction.distinct,List.mem_cons,not_or] at dp
  refine ⟨fun eq => dp.1.2.2 (eq ▸ rest),?_⟩
  intro i eq
  cases i
  · exact dp.2.1.2 (eq ▸ rest)
  exact dp.2.2.1 (eq ▸ rest)

theorem Ready.doors (h : r.Ready n) :
    Physical.Ready r.switches r.tube corner0 r.body := by
  constructor
  · intro m hm active
    obtain ⟨u,has,eq⟩ := h.active hm active
    obtain ⟨_,part,inside,bridge⟩ := h.code _ _ has
    constructor
    · intro hit
      have start := (far has).mp hit
      have out := h.print.no_start
      have bad := start.1
      rw [out] at bad
      contradiction
    · intro x hx
      rw [eq] at hx
      exact (far has).mpr (h.print.bridge h.stock part inside bridge hx)
    · intro y hy
      exact ((far has).mp hy).1
    intro x y tx away hit e
    obtain ⟨k,hk,hx,own⟩ := assign_member tx
    change r.owner k = r.owner m at own
    have stamp : r.Stamped (r.owner m) x := own ▸ h.origin k hk _ hx
    obtain ⟨p,q,wire,ink,cut⟩ := stamp
    have result := ((far has).mp hit).contact part inside tx
      (fun mem => away ((far has).mpr mem)) e wire (ink.fits h.print) (cut u has)
    rwa [eq]
  intro m k hm hk fm fk eq
  obtain ⟨u,hu,one⟩ := h.active hm fm
  obtain ⟨v,hv,two⟩ := h.active hk fk
  change r.owner m = r.owner k at eq
  rw [eq] at hu
  have same := Option.some.inj (hu.symm.trans hv)
  rw [one,two,same]

theorem Ready.directions (h : r.Ready n) :
    h.print.picture.direction r.switches r.body := by
  intro m hm active v real y near far_y
  obtain ⟨u,has,_⟩ := h.active hm active
  obtain ⟨_,part,inside,_⟩ := h.code _ _ has
  rw [wanted has]
  exact ((far has).mp far_y).wanted part inside real near.2

#print axioms Ready.print
#print axioms Ready.doors
#print axioms Ready.directions

end Raw
end Grid
