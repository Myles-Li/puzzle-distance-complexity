-- SPDX-License-Identifier: MIT
-- 编译完毕的点与弧沿根重命名，实际的 Option W 点号直接对应格点和格路。
import RibbonCompile
import FrameLocked
import RibbonProjection
namespace Weave.Joined
open ArcNet Marked Bosboom RibbonLayout Scene DirectedTRVB Cubic
variable {X C : Type} {j : Job X C} {t c : Nat}
    (b : Joined j t c)

abbrev W := Nonroot b.q.mark j.u.root
def read : Option b.W → b.q.T
  | none => source b.q.mark j.u.root
  | some v => v.val

def dig : Digraph b.W :=
  letI := b.q.eq
  collapsed b.q.net b.q.mark j.u.root

theorem read_inj : Injective b.read := by
  intro x y h
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some v => exact False.elim (v.property h.symm)
  | some v =>
    cases y with
    | none => exact False.elim (v.property h)
    | some w => exact congrArg some (Subtype.eq h)

theorem read_target (e : Edge b.W) :
    b.read (b.dig.target e) = (b.q.net.send (b.read e.1,e.2)).1 := by
  letI := b.q.eq
  let a := portIso b.q.mark j.u.root
  have r (x : Option b.W) : b.read x = a.undo x := by cases x <;> rfl
  rw [r,r]
  exact a.left (b.q.net.send (a.back e)).1

def fromA (v : Option b.W) := b.map.src (b.read v)
def fromB (v : Option b.W) := b.map.dst (b.read v)

theorem joined (v : Option b.W) : Firm j.u j.cs (b.fromB v) (b.fromA v) :=
  b.fixed _

theorem rootA : b.fromA none = .base (.main (.var j.u.root)) :=
  (b.rem _ _).mpr rfl

theorem elsewhere (v : b.W) : b.fromA (some v) ≠ .base (.main (.var j.u.root)) :=
  fun h => v.property ((b.rem v.val _).mp h)

theorem nextA (e : Edge b.W) :
    ((Frame.specKey j.u).send (b.fromA e.1,e.2)).1 = b.fromB (b.dig.target e) := by
  have a := b.free (b.read e.1,e.2)
  change (j.desc.send _).1 = b.map.dst (b.read (b.dig.target e))
  rw [b.read_target]
  exact congrArg Prod.fst a

def pos (v : Point b.W) : Place X C :=
  place v.2 (if v.2 then b.fromA v.1 else b.fromB v.1)

def arc : Link b.W → Route X C
  | .free e => Weave.optional j.u (b.fromA e.1,e.2)
  | .rigid v => locked j.u (b.fromB v) (b.fromA v)

def diagram (a : FrameDrawing X C) := drawing a j.cs b.pos b.arc

theorem liveA (v : Option b.W) : active j.cs.length (b.fromA v) := (b.live _).2
theorem liveB (v : Option b.W) : active j.cs.length (b.fromB v) := (b.live _).1

theorem pos_ok (v : Point b.W) : (b.pos v).ok j.cs.length := by
  rw [pos,place_ok]
  split
  · exact b.liveA _
  exact b.liveB _

variable (top : OneColumn j.u.topColumn) (bot : OneColumn j.u.botColumn)

theorem uniqueA : Injective b.fromA := fun {_ _} h => b.read_inj (b.src_inj top bot h)
theorem uniqueB : Injective b.fromB := fun {_ _} h => b.read_inj (b.dst_inj top bot h)

theorem pos_unique (v w : Point b.W) (h : b.pos v = b.pos w) : v = w := by
  obtain ⟨x,m⟩ := v
  obtain ⟨y,n⟩ := w
  obtain ⟨eq,a⟩ := place_inj h
  change m = n at eq
  subst n
  cases m
  · exact Prod.ext (b.uniqueB top bot a) rfl
  · exact Prod.ext (b.uniqueA top bot a) rfl

end Weave.Joined

