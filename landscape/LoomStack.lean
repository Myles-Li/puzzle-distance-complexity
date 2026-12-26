/-
SPDX-License-Identifier: MIT
递归合成任意层数的真实经过路径。先存档，再下行，完成子层，
最后反向上行并消档。各层只消耗自己的一份行程损失。
-/
import LoomArchive
open Belt ClearRows Parking OptimalSearch
namespace Loom.Route
set_option maxHeartbeats 1400000
variable {T : Type} {d : Data T} {a : Int} {r m : Nat} {x y u v : Box T}
  {F : XY → XY} {s : Supply d r} {c : Nat → Pick r}

def fee (d : Data T) (m : Nat) := m*(8*d.n+6)
def depth (r m : Nat) := m*(r*r)

-- F 是所有选择共用的输入格到最终格变换。中点 u 则保留了每个选择。
def Realized (s : Supply d r) (a : Int) (m : Nat) (F : XY → XY) :=
  ∀ x, Solid d.n x → x.2=(a,1) → Stack d x a (d.n/64) m → ∀ c,
    ∃ u v, PathCost d x u (depth r m) (fee d m) ∧
      PathCost d u v 0 (fee d m) ∧ Mapped F x v ∧ Guard a x u ∧ Archive s a m c x u

theorem head_return {strip : Strip d a r} {code : Pick r}
    (p : Fixed (a+3) F) (ok : Solid d.n x) (blank : x.2=(a,1))
    (ready : Belt.Ready d a d.L d.R x) (oy : Solid d.n y) (by0 : y.2=(a,1))
    (forward : ∀ i, y.1 i=strip.before code (x.1 i))
    (ov : Solid d.n v) (tail : Mapped F y v) :
    ∃ z, PathCost d v z 0 (8*d.n) ∧ Mapped (combine strip F) x z := by
  have tagged (i : T) (inside : Zone a (x.1 i)) :
      v.1 i=strip.before code (x.1 i) := by
    rw [tail.2,forward,p.upper (strip.keep code _ inside)]
  have outside (i : T) (away : ¬Zone a (x.1 i)) : ¬Zone a (v.1 i) :=
    stays_out (d:=d) p oy ov by0 tail i (by rw [forward,strip.lock _ _ away]; exact away)
  obtain ⟨z,cost,rest,act⟩ := strip.back code x v ok blank ready ov (tail.1.trans by0) tagged outside
  refine ⟨z,cost,rest.trans blank.symm,?_⟩
  intro i
  rw [act,combine]
  split
  · rfl
  · rename_i no
    rw [tail.2,forward,strip.lock _ _ no]

theorem raise_one (R : Range d a (d.n/64)) (fixed : Fixed (a+3) F)
    (lower : Realized s (a+3) m F) : Realized s a (m+1) (combine (s a R) F) := by
  intro x ok blank plan c
  have ready := plan.here.2
  obtain ⟨y,go,by0,forward⟩ := (s a R).forward (c 0) x ok blank ready
  have downPath := descent (d:=d) (m:=3) (solid go) by0 R.last
  have sub := later plan ok blank (solid downPath) forward
  obtain ⟨u,w,first,second,matchW,guard,record⟩ :=
    lower _ (solid downPath) (down_blank by0 3) sub (fun t => c (t+1))
  obtain ⟨v,up,matchV⟩ := return_cost (d:=d) (m:=3) fixed.column (solid go) by0 R.last
    (solid second) matchW
  obtain ⟨z,finish,matchZ⟩ := head_return fixed ok blank ready (solid go) by0 forward
    (solid up) matchV
  refine ⟨u,z,?_,?_,matchZ,lift_guard forward guard,lift_archive R forward guard record⟩
  · have hi := chain go downPath (L:=r*r) (H:=8*d.n+6) (by omega) (by omega)
    exact chain hi first (by unfold depth; rw [Nat.succ_mul]; omega)
      (by unfold fee; rw [Nat.succ_mul m]; omega)
  · have hi := chain up finish (L:=0) (H:=8*d.n+6) (by omega) (by omega)
    exact chain second hi (by omega) (by unfold fee; rw [Nat.succ_mul m]; exact Nat.le_refl _)

theorem stack_path (s : Supply d r) (lanes : Lanes d a m) :
    ∃ F, Fixed a F ∧ Realized s a m F := by
  induction m generalizing a with
  | zero =>
    refine ⟨id,fun _ _ => rfl,?_⟩
    intro x ok _ _ c
    have base := still d ok
    simp only [depth,fee,Nat.zero_mul]
    exact ⟨x,x,base,base,⟨rfl,fun _ => rfl⟩,fun _ _ _ => rfl,fun _ h => by omega⟩
  | succ m ih =>
    obtain ⟨F,fix,run⟩ := ih lanes.tail
    exact ⟨_,fix.combine (s a lanes.first),raise_one lanes.first fix run⟩

theorem archive_inj {c f : Nat → Pick r} (ok : Solid d.n x) (blank : x.2=(a,1))
    (left : Archive s a m c x y) (right : Archive s a m f x y) :
    ∀ t i, t<m → i<r → (c t).f i=(f t).f i := by
  intro t i ht hi
  obtain ⟨R,readL⟩ := left t ht
  obtain ⟨_,readR⟩ := right t ht
  refine (s _ R).decode _ _ ?_ i hi
  intro z zone inb
  have off : z≠x.2 := by
    intro e
    rw [e,blank] at zone
    unfold Zone at zone
    omega
  obtain ⟨j,hj⟩ := ok.2 z inb off
  subst z
  exact (readL j zone).symm.trans (readR j zone)

#print axioms stack_path
#print axioms archive_inj
end Loom.Route
