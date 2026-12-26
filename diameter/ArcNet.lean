-- SPDX-License-Identifier: MIT
-- 端口置换。每个点对应一条 B→A 匹配弧。A 的两个可选出端接到 B 的两个入端。
import BuildTree
namespace ArcNet
open Marked DirectedTRVB

structure Network (A : Type) where
  send : Arc A → Arc A
  recv : Arc A → Arc A
  left : ∀ e, recv (send e) = e
  right : ∀ e, send (recv e) = e

variable {A B : Type} {g : Network A} {k : Arc A → Bool}

def target (g : Network A) (e : Arc A) := (g.send e).1

def Closed (g : Network A) (k : Arc A → Bool) (P : A → Prop) :=
  ∀ e, k e = true → P e.1 → P (target g e)

def Linked (g : Network A) (k : Arc A → Bool) :=
  ∀ P : A → Prop, Closed g k P → ∀ x y, P x → P y

def In (g : Network A) (k : Arc A → Bool) :=
  ∀ x, k (g.recv (x,false)) ≠ k (g.recv (x,true))

structure Full (g : Network A) (k : Arc A → Bool) : Prop where
  out : Out k
  inp : In g k
  linked : Linked g k

def next (g : Network A) (k : Arc A → Bool) (v : A) := target g (chosen k v)

theorem reaches (h : Full g k) : AllReach (Step (next g k)) := by
  intro x y
  apply h.linked (fun t => Walk (Step (next g k)) x t) _ x y (Walk.refl x)
  intro e he w
  have st : Step (next g k) e.1 (target g e) := by
    unfold Step next
    rw [chosen_of_true h.out he]
  exact w.append (.one st)

theorem propagation (ho : Out k) (all : AllReach (Step (next g k))) : Linked g k := by
  intro P stable x y
  exact propagate (P := P) (fun v => stable (chosen k v) (chosen_true ho v)) (all x y)

theorem out_same {x y : Arc A} (ho : Out k) (eq : x.1 = y.1)
    (hx : k x = true) (hy : k y = true) : x = y := by
  exact (chosen_of_true ho hx).symm.trans
    ((congrArg (chosen k) eq).trans (chosen_of_true ho hy))

-- 若存在局部闭圈，任一圈外点即给出与单圈性的矛盾。
theorem two_cycle (h : Full g k) {a b : Arc A}
    (ab : target g a = b.1) (ba : target g b = a.1)
    (z : A) (na : z ≠ a.1) (nb : z ≠ b.1) :
    ¬(k a = true ∧ k b = true) := by
  rintro ⟨ka,kb⟩
  let P := fun x => x = a.1 ∨ x = b.1
  have cl : Closed g k P := by
    intro e he hp
    rcases hp with ha | hb
    · rw [out_same h.out ha he ka]
      exact Or.inr ab
    · rw [out_same h.out hb he kb]
      exact Or.inl ba
  exact nb ((h.linked P cl _ z (Or.inl rfl)).resolve_left na)

def Loopless (g : Network A) := ∀ e, target g e ≠ e.1

theorem no_loop (h : Full g k) (e : Arc A) (z : A) (ne : z ≠ e.1)
    (he : k e = true) : target g e ≠ e.1 :=
  fun eq => two_cycle h eq eq z ne ne ⟨he,he⟩

def direct (g : Network (Option A)) : Digraph A where
  target := target g
  entering v i := g.recv (v,i)
  covers e := ⟨(g.send e).2,g.left e⟩
  correct v i := congrArg Prod.fst (g.right (v,i))
  slot e := (g.send e).2
  back e := g.left e
  forward v i := congrArg Prod.snd (g.right (v,i))

theorem orbit_iff {g : Network (Option A)} {k : Arc (Option A) → Bool} :
    Full g k ↔ Orbit (direct g) k := by
  constructor
  · intro h
    exact ⟨h.out,h.inp,reaches h⟩
  · rintro ⟨out,inp,walk⟩
    exact ⟨out,inp,propagation out walk⟩

-- 在最终阶段才指定根，先用双射把顶点重编号到 Option W。
structure Iso (A B : Type) where
  to : A → B
  undo : B → A
  left : ∀ a, undo (to a) = a
  right : ∀ b, to (undo b) = b

namespace Iso
variable (r : Iso A B)

def edge (x : Arc A) : Arc B := (r.to x.1,x.2)
def back (x : Arc B) : Arc A := (r.undo x.1,x.2)

@[simp] theorem leftEdge (x : Arc A) : r.back (r.edge x) = x := by
  simp [back,edge,r.left]
@[simp] theorem rightEdge (x : Arc B) : r.edge (r.back x) = x := by
  simp [back,edge,r.right]

def relabel (g : Network A) : Network B where
  send x := r.edge (g.send (r.back x))
  recv x := r.edge (g.recv (r.back x))
  left x := by simp [g.left]
  right x := by simp [g.right]

def push (k : Arc A → Bool) (e : Arc B) := k (r.back e)

theorem pushed (h : Full g k) : Full (r.relabel g) (r.push k) := by
  refine ⟨fun v => h.out (r.undo v),?_,?_⟩
  · intro x
    simp only [push,relabel,leftEdge]
    exact h.inp _
  · intro P cl x y hx
    let F := fun v => P (r.to v)
    have closed : Closed g k F := by
      intro e he hv
      have step := cl (r.edge e) (by simp [push,he]) hv
      simp only [target,relabel,leftEdge] at step
      exact step
    have res := h.linked F closed (r.undo x) (r.undo y)
    simpa [F,r.right] using res (by simpa [F,r.right] using hx)

theorem pulled {q : Arc B → Bool} (h : Full (r.relabel g) q) :
    Full g (fun e => q (r.edge e)) := by
  refine ⟨fun v => h.out (r.to v),?_,?_⟩
  · intro x
    have hi := h.inp (r.to x)
    simpa [relabel,back,r.left] using hi
  · intro P cl x y hx
    let F := fun v => P (r.undo v)
    have closed : Closed (r.relabel g) q F := by
      intro e he hv
      have step := cl (r.back e) (by simpa using he) hv
      simpa [F,target,relabel,edge,r.left] using step
    have res := h.linked F closed (r.to x) (r.to y)
    simpa [F,r.left] using res (by simpa [F,r.left] using hx)
end Iso
end ArcNet

