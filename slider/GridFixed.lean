-- SPDX-License-Identifier: MIT
import GridFactory

/-!
固定工厂的各普通方块逐格保持不变。单根开关管上仅中央桥块可能变化，
连通管身、门叶、两个头和根干的材料均不受输入位影响。
-/
namespace Grid
open TileCharge Physical Upper Upper.Forge Upper.Pipe Upper.Units
open Upper.Corner Upper.Diagonal
variable {k : Kit} {m : Mark} {j : Nat} {u : Post}
variable (f g : Nat → Bool)

theorem stable_center (o : Cell) (z y : Bool) (m : Mark) (ne : m ≠ bridge o z) :
    Unit.box m ∈ center o z z → Unit.box m ∈ center o y y := by
  cases z <;> cases y <;> simp [center,extra,ne]
  all_goals
    rintro (p | q)
    · exact .inl p
    exact .inr (.inl q)

theorem stable_switch (t : SwitchBody k j u)
    (off : m.lo ≠ u.pivot k.size) :
    Unit.box m ∈ (retargetSwitch f t).materials (f j) →
      Unit.box m ∈ (retargetSwitch g t).materials (g j) := by
  intro hit
  obtain ⟨v,hv,eq⟩ := List.mem_map.mp hit
  cases v with
  | dot => contradiction
  | box q =>
    change Unit.box (flipMark u.cut.axis q) = Unit.box m at eq
    have same := Unit.box.inj eq
    refine List.mem_map.mpr ⟨.box q,?_,eq⟩
    have ne : q ≠ bridge (u.anchor k.size) (f j) := by
      intro h
      rw [h] at same
      have t : (u.reset (f j)).bridge k.size = m := same
      exact off ((congrArg Mark.lo t.symm).trans ((u.reset (f j)).bridge_lo _))
    rcases mem_cat.mp hv with prev | mid
    · exact mem_cat.mpr (.inl prev)
    exact mem_cat.mpr (.inr (stable_center _ _ _ _ ne mid))


def QuietAt (k : Kit) (j : Nat) (t : Mark) := ∀ u, k.post j = some u → t.lo ≠ u.pivot k.size

theorem stable_rod (t : Rod k j) (off : QuietAt k j m) :
    Unit.box m ∈ (retargetRod f t).sets none →
      Unit.box m ∈ (retargetRod g t).sets none := by
  cases t with
  | empty => exact fun h => h
  | ordinary => exact fun h => h
  | marked u tag t => exact stable_switch f g t (off _ tag)

theorem stable_bank (a : Factory k) (off : QuietAt k j m) :
    Unit.box m ∈ (retargetFactory f a).kit.bank j →
      Unit.box m ∈ (retargetFactory g a).kit.bank j := by
  unfold Factory.kit
  simp only [Factory.bank,retargetFactory,Kit.reset]
  split
  · exact fun h => h
  split
  · exact fun h => h
  split
  · exact fun h => h
  split
  · exact stable_rod f g (a.rod j) off
  exact fun h => h


theorem quiet_iff (a : Factory k) {n : Nat} (spec : Spec k n) (hj : j ∈ k.ids)
    (mem : Unit.box m ∈ (retargetFactory f a).kit.bank j) :
    (retargetFactory f a).kit.plan.sw.active m = false ↔ QuietAt k j m := by
  have ok := (retargetFactory f a).ready (reset_spec f spec)
  have own := ok.owns hj mem
  let r := (retargetFactory f a).kit.raw
  change r.switches.active m = false ↔ _
  change r.owner m = j at own
  simp only [Raw.switches,own]
  change (match (k.reset f).post j with
    | none => false
    | some u => decide (m.lo = u.pivot k.size)) = false ↔ QuietAt k j m
  cases e : k.post j with
  | none => simp [reset_none f e,QuietAt,e]
  | some u =>
    simp [reset_some f e,QuietAt,e]
    rfl

theorem stable_quiet (a : Factory k) {n : Nat} (spec : Spec k n)
    (mem : m ∈ (retargetFactory f a).kit.quiet) :
    m ∈ (retargetFactory g a).kit.quiet := by
  obtain ⟨body,off⟩ := (Kit.quiet_iff _ _).mp mem
  let l := (retargetFactory f a).kit
  let r := (retargetFactory g a).kit
  obtain ⟨all,lo⟩ := (without_spec (l.special.map Mark.lo) l.all m).mp body
  obtain ⟨j,hj,stock⟩ := (collect_spec l.bank l.ids m).mp all
  have away := (quiet_iff f a spec hj stock).mp off
  have next := stable_bank f g a away stock
  refine (r.quiet_iff m).mpr ⟨?_,(quiet_iff g a spec hj next).mpr away⟩
  exact (without_spec (r.special.map Mark.lo) r.all m).mpr
    ⟨(collect_spec r.bank r.ids m).mpr ⟨j,hj,next⟩,lo⟩

#print axioms stable_switch
#print axioms stable_bank
#print axioms stable_quiet

end Grid
