-- SPDX-License-Identifier: MIT
-- 按开关所在的真实方块计错。转置只变换坐标，启用标记仍恰好一个。
import Stockpile

namespace Upper.Forge
open TileCharge Pipe Units Network
open Grid (Kit Post Scale)
open Corner (flip mirror flipMark)

variable {r : Kit} {n j : Nat} {u : Post} {x : Cell} {i : Bool}
variable {vs : List Nat} {m : Mark}

def charge (s : Scale) (vs : List Nat) (tag : Option Post) (m : Mark) :=
  match tag with
  | none => false
  | some u => decide (m.lo = u.pivot s) && decide (u.Wanted ∉ vs)

theorem stated_fee {f g : Mark → Bool} {a : Net} (ok : Compensated f a)
    (eq : ∀ m, Unit.box m ∈ a → g m = f m) : Compensated g a := by
  induction ok generalizing g with
  | plain all =>
    apply Compensated.plain
    intro a ha
    obtain ⟨m,rfl,q⟩ := all a ha
    exact ⟨_,rfl,(eq m ha).trans q⟩
  | @center f o b z quiet cost =>
    apply Compensated.center
    · intro i
      rw [eq _ (by cases i <;> simp [Diagonal.center,mem_cat])]
      exact quiet i
    rw [eq _ (by simp [Diagonal.center,mem_cat]),cost]
  | cat _ _ left right =>
    exact .cat (left (fun m h => eq m (mem_cat.mpr (.inl h))))
      (right (fun m h => eq m (mem_cat.mpr (.inr h))))
  | mirror i _ ih =>
    apply Compensated.mirror
    exact ih (fun m h => eq _ (mirror_in h))

theorem pivot_iff (s : Scale) (u : Post) (m : Mark) :
    (flipMark u.cut.axis m).lo = u.pivot s ↔ m.lo = u.anchor s := by
  have e : (flipMark u.cut.axis m).lo = flip u.cut.axis m.lo := by cases u.cut.axis <;> rfl
  rw [e]
  change flip u.cut.axis m.lo = flip u.cut.axis (u.anchor s) ↔ _
  exact ⟨Corner.reverse_eq,congrArg _⟩

theorem SwitchBody.outside {t : SwitchBody r j u} (h : Spec r n)
    (tag : r.post j = some u) {b : Bool} {e : Hop} (mem : e ∈ t.wire b) :
    e.m.lo ≠ u.anchor r.size := by
  intro same
  have on : Has (net (t.wire b)) e.m.lo := ⟨_,List.mem_map.mpr ⟨_,mem,rfl⟩,Grid.lower_left _⟩
  have home := ((t.wound b).cover _).mp on
  rw [same] at home
  have rim := (t.legal h tag).2.2.2 _ _ home (by
    change Diagonal.Window (u.anchor r.size) (u.anchor r.size)
    unfold Diagonal.Window
    omega)
  change Diagonal.Rim (u.anchor r.size) (u.anchor r.size) at rim
  unfold Diagonal.Rim at rim
  omega

theorem SwitchBody.tally (t : SwitchBody r j u) (h : Spec r n)
    (tag : r.post j = some u) (vs : List Nat) :
    Compensated (charge r.size vs (some u)) (t.materials (choice vs u)) := by
  apply Compensated.mirror
  apply Compensated.cat
  · have loop (b : Bool) : Compensated
        (fun m => charge r.size vs (some u) (flipMark u.cut.axis m)) (net (t.wire b)) := by
      apply Compensated.loop
      intro e mem
      simp [charge,pivot_iff,t.outside h tag mem]
    exact .cat (loop false) (loop true)
  apply Compensated.center
  · intro k
    have ne : (Diagonal.leaf t.body.halves.o k).lo ≠ u.anchor r.size := by
      intro z
      have dx := congrArg Prod.fst z
      cases k <;> simp [Diagonal.leaf,Diagonal.atC,body,Diagonal.Cut.halves,tile] at dx <;> omega
    simp [charge,pivot_iff,ne]
  have gate : (Diagonal.bridge t.body.halves.o u.z).lo = u.anchor r.size := rfl
  simp [charge,pivot_iff,gate,choice_agrees vs u]

theorem Rod.tally (t : Rod r j) (h : Spec r n) (mem : j ∈ r.rest) (i : Bool) (vs : List Nat) :
    Compensated (charge r.size vs (r.post j)) (t.sets (some (i,vs))) := by
  cases t with
  | empty => contradiction
  | ordinary tag =>
    rw [tag]
    exact Compensated.loop (fun _ _ => rfl)
  | marked u tag t =>
    rw [tag]
    exact t.tally h tag vs

namespace Factory
variable (a : Factory r)

theorem local_fee (h : Spec r n) (mem : j ∈ r.rest) (vs : List Nat)
    (live : Unit.box m ∈ a.bank none j) :
    a.kit.plan.sw.miss vs m = charge r.size vs (r.post j) m := by
  have id : j ∈ a.kit.ids := by change j ∈ r.ids; simp [Kit.ids,mem]
  have named : a.kit.raw.owner m = j := (a.ready h).owns id live
  unfold Physical.Switches.miss
  change (a.kit.raw.switches.active m && decide (a.kit.raw.switches.want m ∉ vs)) = _
  have key : a.kit.raw.post j = r.post j := rfl
  simp only [Grid.Raw.switches,named,key]
  cases r.post j <;> rfl

theorem fee (h : Spec r n) (i : Bool) (vs : List Nat) (j : Nat) (mem : j ∈ r.rest) :
    Compensated (a.kit.plan.sw.miss vs) (a.bank (some (i,vs)) j) := by
  have id : j ∈ r.ids := by simp [Kit.ids,mem]
  apply stated_fee (f := charge r.size vs (r.post j))
  · rw [a.other h _ mem]
    exact (a.rod _).tally h mem _ _
  intro m lit
  exact a.local_fee h mem _ ((a.same h _ _ id _).mp lit)

#print axioms SwitchBody.tally
#print axioms fee
end Factory

-- MARKER
end Upper.Forge
