-- SPDX-License-Identifier: MIT
-- 端口列表已空时，每条可选弧直接落在模板的一段上。强连通把根的单点纤维传播给全图。
import RibbonDrive
import RibbonStrong
import RibbonFirmProof
namespace Weave
open ArcNet Marked Bosboom RibbonLayout
variable {X C A : Type} {j : Job X C} {t c : Nat}

structure Joined (j : Job X C) (t c : Nat) where
  q : Plan.Done (base j.u.order) j.initial
  map : Places X C q.T
  free : ∀ e, j.desc.send (mapArc map.src e) = mapArc map.dst (q.net.send e)
  rem : Remembers map q.mark
  fixed : Fixed map (Firm j.u j.cs)
  ties : q.plan.ties = t
  cols : q.plan.columns = c

theorem empty_keys {xs : List (Item A C)} (h : keys xs = []) : xs=[] := by
  cases xs with
  | nil => rfl
  | cons => contradiction

def Closed.finish (b : Closed j [] t c) : Joined j t c := by
  letI := b.eq
  have h := empty_keys b.book.spec
  let q := b.book.code.reorder (s := []) (by intro e; rw [h]; rfl)
  have e := b.book.slots
  rw [h] at e
  exact ⟨⟨b.T,b.eq,b.book.net,b.book.mark,q⟩,b.book.map,e,
    b.book.rem,b.fixed,b.book.ties,b.book.cols⟩

namespace Joined
variable (b : Joined j t c)
    (top : OneColumn j.u.topColumn) (bot : OneColumn j.u.botColumn)

theorem live (v : b.q.T) :
    active j.cs.length (b.map.dst v) ∧ active j.cs.length (b.map.src v) :=
  Firm.live j.schedule (b.fixed v)

theorem forwards {v w : b.q.T} (e : b.map.dst v = b.map.dst w) :
    b.map.src v = b.map.src w := by
  have h := b.fixed v
  rw [e] at h
  exact Firm.forward top bot j.schedule h (b.fixed w)

theorem next_equal {v w : b.q.T} (i : Bool)
    (h : b.map.src v = b.map.src w) :
    mapArc b.map.dst (b.q.net.send (v,i)) = mapArc b.map.dst (b.q.net.send (w,i)) := by
  rw [←b.free,←b.free]
  simp [mapArc,h]

theorem src_inj : Injective b.map.src := by
  intro x y eq
  let bad (v : b.q.T) := ∃ w, b.map.src v = b.map.src w ∧ v ≠ w
  have step : ∀ e : Arc b.q.T, bad e.1 → bad (b.q.net.send e).1 := by
    rintro ⟨v,i⟩ ⟨w,hw,ne⟩
    have h := b.next_equal i hw
    refine ⟨(b.q.net.send (w,i)).1,b.forwards top bot (congrArg Prod.fst h),?_⟩
    intro g
    have s := congrArg Prod.snd h
    have r : b.q.net.send (v,i) = b.q.net.send (w,i) := Prod.ext g s
    have q := congrArg b.q.net.recv r
    rw [b.q.net.left,b.q.net.left] at q
    exact ne (congrArg Prod.fst q)
  letI := b.q.eq
  apply Decidable.byContradiction
  intro ne
  let root : Node X C := .main (.var j.u.root)
  obtain ⟨w,e,f⟩ := strong_all b.q.plan bad step x (b.q.mark root) ⟨y,eq,ne⟩
  have a := (b.rem (b.q.mark root) root).mpr rfl
  exact f ((b.rem w root).mp (e.symm.trans a)).symm

theorem dst_inj : Injective b.map.dst :=
  fun {_ _} h => b.src_inj top bot (b.forwards top bot h)

end Joined
end Weave
#print axioms Weave.Joined.src_inj

