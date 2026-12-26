-- SPDX-License-Identifier: MIT
import GridSort

/-!
逐一给出逻辑位的物理三循环。每个开关恰对应一块且互不重复，
其余普通方块通过过滤得到。
-/
namespace Grid
open TileCharge Physical SwitchCost
variable {m n : Nat} {k : Kit} {w : Wires m} {z : Bits m} {t : Mark}

def Kit.quiet (k : Kit) := k.plan.body.filter (fun t => !k.plan.sw.active t)

def Wires.signal (w : Wires m) (z : Bits m) (k : Kit) (i : Fin m) :=
  (w.select z i).post k.drawing k.size (w.pipe i)

def Wires.live (w : Wires m) (z : Bits m) (k : Kit) (i : Fin m) :=
  (w.signal z k i).bridge k.size

theorem Kit.quiet_iff (k : Kit) (t : Mark) :
    t ∈ k.quiet ↔ t ∈ k.plan.body ∧ k.plan.sw.active t = false := by
  unfold quiet
  generalize k.plan.body = ms
  induction ms with
  | nil => simp [List.filter]
  | cons x ms ih =>
    rw [List.filter]
    by_cases eq : t = x
    · subst x
      cases e : k.plan.sw.active t <;> simp [e,ih]
    split <;> simp [eq,ih]

namespace Marked

theorem signal (slots : Marked k (w.tags z)) (i : Fin m) :
    k.post (w.pipe i) = some (w.signal z k i) := by
  rw [slots.code,signals,w.tags_pipe]
  rfl

theorem stock (slots : Marked k (w.tags z)) (h : k.Ready n) (i : Fin m) :
    Upper.Unit.box (w.live z k i) ∈ k.bank (w.pipe i) := (h.post _ _ (slots.signal i)).2.2.2

theorem live_body (slots : Marked k (w.tags z)) (h : k.Ready n) (i : Fin m) :
    w.live z k i ∈ k.plan.body :=
  h.normal_body (h.post _ _ (slots.signal i)).1 (slots.stock h i)

theorem live_owner (slots : Marked k (w.tags z)) (h : k.Ready n) (i : Fin m) :
    k.raw.owner (w.live z k i) = w.pipe i := h.owns (slots.pipe_mem i) (slots.stock h i)

theorem live_want (slots : Marked k (w.tags z)) (h : k.Ready n) (i : Fin m) :
    k.plan.sw.want (w.live z k i) = if z i then w.right i else w.left i := by
  have code : k.raw.post (k.raw.owner (w.live z k i)) = some (w.signal z k i) := by
    rw [slots.live_owner h i]
    exact slots.signal i
  exact (Raw.wanted code).trans ((w.select z i).wanted _ _ _)

theorem live_on (slots : Marked k (w.tags z)) (h : k.Ready n) (i : Fin m) :
    k.plan.sw.active (w.live z k i) = true := by
  have yes := (h.vote_iff (fun _ => true) (slots.pipe_mem i) (slots.stock h i)
    (slots.signal i)).mpr ⟨rfl,rfl⟩
  exact (Bool.and_eq_true _ _).mp yes |>.1

theorem live_all (slots : Marked k (w.tags z)) (h : k.Ready n) (mem : t ∈ k.plan.body)
    (onb : k.plan.sw.active t = true) : ∃ i, w.live z k i = t := by
  obtain ⟨u,post,eq⟩ := h.compile.active mem onb
  change k.post (k.raw.owner t) = some u at post
  rw [slots.code,signals] at post
  cases e : w.tags z (k.raw.owner t) with
  | none => rw [e] at post; contradiction
  | some a =>
    rw [e] at post
    obtain ⟨i,id_j,sel⟩ := (w.tags_iff _ _ _).mp e
    change some (a.post _ _ _) = some u at post
    refine ⟨i,?_⟩
    rw [Wires.live,Wires.signal,sel,id_j,Option.some.inj post]
    exact eq.symm

end Marked

theorem same_lo (h : k.Ready n) {a b : Mark} (ha : a ∈ k.plan.body)
    (hb : b ∈ k.plan.body) (eq : a.lo = b.lo) : a = b := by
  have l := lookup_hit h.fresh (RootPlan.body_in (d := k.plan) ha) (lower_left a)
  have r := lookup_hit h.fresh (RootPlan.body_in (d := k.plan) hb) (lower_left b)
  rw [eq] at l
  exact Option.some.inj (l.symm.trans r)

theorem Marked.live_one (slots : Marked k (w.tags z)) (h : k.Ready n)
    (i j : Fin m) (eq : (w.live z k i).lo = (w.live z k j).lo) : i = j := by
  have e := same_lo h (slots.live_body h i) (slots.live_body h j) eq
  apply w.one
  rw [← slots.live_owner h,← slots.live_owner h,e]

theorem Marked.body_iff (slots : Marked k (w.tags z)) (h : k.Ready n) (t : Mark) :
    t ∈ k.plan.body ↔ t ∈ k.quiet ∨ ∃ i, w.live z k i = t := by
  rw [k.quiet_iff]
  constructor
  · intro mem
    cases e : k.plan.sw.active t with
    | false => exact .inl ⟨mem,rfl⟩
    | true => exact .inr (slots.live_all h mem e)
  rintro (p | ⟨i,rfl⟩)
  · exact p.1
  exact slots.live_body h i

#print axioms Marked.live_want
#print axioms Marked.live_on
#print axioms Marked.live_one
#print axioms Marked.body_iff

end Grid
