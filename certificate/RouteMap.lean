-- SPDX-License-Identifier: MIT
-- 上界的原始输入。所有条件均在未放大前的单位边、顶点或布尔标记上检查。
-- Kit 只用于记录公共参数。这里不使用其中的 bank，稍后由真实方块表生成。
import GridKit
import Lattice
import MirrorNet

namespace Upper.Forge
open TileCharge Coarse
open Grid (Kit Scale Post ahead JunctionAt)
open Physical (RootPlan coord along across)

structure Segment where
  low : Cell
  axis : Bool
  deriving DecidableEq

namespace Segment
def high (e : Segment) := ahead e.axis e.low
def endAt (e : Segment) (i : Bool) := if i then e.high else e.low
def At (e : Segment) (p : Cell) := p = e.low ∨ p = e.high
def Used (e : Segment) (r : Kit) (j : Nat) := r.drawing.At e.low e.high j
def start (i : Bool) : Segment := ⟨source,i⟩
def turn (i : Bool) : Segment := ⟨elbow,i⟩
def selected (u : Post) : Segment := ⟨u.cut.low,u.cut.axis⟩

theorem step_along (e : Segment) :
    along e.axis e.high = along e.axis e.low + 1 ∧ across e.axis e.high = across e.axis e.low := by
  rcases e with ⟨p,i⟩
  cases i <;> exact ⟨rfl,rfl⟩

theorem selected_high (u : Post) : (selected u).high = u.cut.high := rfl

theorem distinct_ends (e : Segment) : e.low ≠ e.high := by
  intro h
  have eq := e.step_along.1
  rw [← h] at eq
  omega

theorem same {e f : Segment} (p : e.low = f.low) (q : e.high = f.high) : e = f := by
  rcases e with ⟨x,i⟩
  rcases f with ⟨y,j⟩
  change x = y at p
  subst y
  cases i <;> cases j <;> simp [high,ahead,southOf,eastOf] at q ⊢ <;> omega

end Segment

def Through (a : Drawing) (p : Cell) :=
  p ≠ source ∧ p ≠ elbow ∧ ¬ JunctionAt a p

def Neighbor (a : Drawing) (e f : Segment) :=
  ∃ p, e.At p ∧ f.At p ∧ Through a p

def Connected (r : Kit) (j : Nat) (P : Segment → Prop) :=
  ∀ e, e.Used r j → P e → ∀ f, f.Used r j → Neighbor r.drawing e f → P f

structure Spec (r : Kit) (n : Nat) : Prop where
  frame : Grid.Frame r.drawing r.plan r.size
  total : r.ids.length = 3*r.t+2
  aligned : r.size.L % 4 = 0
  room : 2*r.size.L + 32 < n
  inside : ∀ e j, Segment.Used e r j →
    0 ≤ e.low.1 ∧ 0 ≤ e.low.2 ∧
    r.size.row e.high.1 + 16 < n ∧ r.size.row e.high.2 + 16 < n
  allLegs : ∀ v, (r.g.legs v).length = 4 → r.drawing.real v
  actual : ∀ v, r.drawing.real v → ∀ q j, (r.drawing.fork v).pin q j →
    r.drawing.At (r.drawing.fork v).pos q j
  elbowOnly : ∀ e j, Segment.Used e r j → e.At elbow → j = r.P ∧ e.low = elbow
  bent : r.drawing.At source elbow r.P
  joins : ∀ i, (Segment.turn i).Used r r.P
  forks : ∀ i, (Segment.start i).Used r (r.Q i)
  plain : ∀ j ∈ r.rest, ∃ e : Segment, e.Used r j
  fibers : ∀ j ∈ r.rest, ∀ P, Connected r j P → (∃ e, e.Used r j ∧ P e) →
      ∀ e, e.Used r j → P e
  center : ∀ P, Connected r r.P P → (∀ i, P (Segment.turn i)) →
      ∀ e, e.Used r r.P → P e
  tails : ∀ i P, Connected r (r.Q i) P → P (Segment.start i) →
      ∀ e, e.Used r (r.Q i) → P e
  marks : ∀ j u, r.post j = some u → j ∈ r.rest ∧ Divides r.drawing j u.cut ∧
      u.atStep = 12*r.size.R+2 ∧ 0 < across u.cut.axis u.cut.low

variable {r : Kit} {n j : Nat} {u : Post} {e : Segment}

theorem Spec.drawing (h : Spec r n) : Valid r.drawing r.P r.Q r.g := h.frame.drawing
theorem Spec.bias (h : Spec r n) : r.bias ≤ 1 := h.frame.bias
theorem Spec.distinct (h : Spec r n) :
    Junction.distinct (r.P::r.Q false::r.Q true::r.rest) := h.frame.distinct

theorem Spec.old (h : Spec r n) (mem : j ∈ r.rest) :
    j ≠ r.P ∧ ∀ i, j ≠ r.Q i := by
  have dp := h.distinct
  simp only [Junction.distinct,List.mem_cons,not_or] at dp
  refine ⟨fun eq => dp.1.2.2 (eq ▸ mem),?_⟩
  intro i eq
  cases i
  · exact dp.2.1.2 (eq ▸ mem)
  exact dp.2.2.1 (eq ▸ mem)

theorem Spec.branch_name (h : Spec r n) (i : Bool) : r.P ≠ r.Q i ∧ r.Q i ≠ r.Q (!i) := by
  have dp := h.distinct
  simp only [Junction.distinct,List.mem_cons,not_or] at dp
  cases i <;> simp only [Bool.not_true,Bool.not_false] <;> omega

theorem Spec.internal (h : Spec r n) (post : r.post j = some u) : u.Internal r.size := by
  have eq := (h.marks _ _ post).2.2.1
  have l := r.size.wide
  have thick := r.size.thick
  unfold Post.Internal
  omega

theorem Spec.start_name (h : Spec r n) (wire : e.Used r j) (p : e.low = source) :
    j = r.Q e.axis := by
  have q := wire
  unfold Segment.Used Segment.high at q
  rw [p] at q
  have eq := h.drawing.start _ _ q
  cases k : e.axis <;> simp [k,NearStart,ahead,southOf,eastOf,source,elbow,Coarse.east,Coarse.south]
    at eq <;> exact eq

theorem Spec.normal (h : Spec r n) (wire : e.Used r j) (mem : j ∈ r.rest) :
    e.low ≠ source ∧ e.low ≠ elbow := by
  exact ⟨fun p => (h.old mem).2 _ (h.start_name wire p),
    fun p => (h.old mem).1 (h.elbowOnly e j wire (.inl p.symm)).1⟩

theorem Spec.small (h : Spec r n) :
    4*(r.plan.D:Int)+100 ≤ r.size.R ∧ (r.plan.depth:Int)+100 ≤ r.size.R ∧
    ∀ i, (r.plan.tip i:Int)+100 ≤ r.size.R := by
  have bd := h.frame.room
  have bias := h.frame.bias
  have s := r.plan.large
  unfold RootPlan.allowance at bd
  unfold RootPlan.D RootPlan.depth RootPlan.tip
  refine ⟨by omega,by omega,?_⟩
  intro i
  split <;> omega

theorem Spec.stairs (h : Spec r n) :
    ∃ m, r.size.L = Stair.width r.plan.depth m := by
  have big := r.size.wide
  have depth := h.small.2.1
  have congr := h.aligned
  have div : (r.plan.depth:Int) % 4 = 0 := by unfold RootPlan.depth; omega
  have q : 0 ≤ (r.size.L-r.plan.depth-16)/4 := by omega
  refine ⟨((r.size.L-r.plan.depth-16)/4).toNat,?_⟩
  rw [Stair.width,Int.toNat_of_nonneg q]
  omega

#print axioms Spec.stairs
#print axioms Spec.normal

-- MARKER
end Upper.Forge
