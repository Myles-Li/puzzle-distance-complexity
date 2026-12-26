-- SPDX-License-Identifier: MIT
import HammingDirection

/-! 已知所有补全的同一最短长度，问是否存在一个处处最优的首步。
    命令 t 置于末位，t=0 时只能走纵向，t=1 时水平无条件可走。 -/
namespace PuzzleLogic
open SwitchCost Form
open Physical (Pos Board)
variable {s a n : Nat}

def Common (β : Pos n) (C : Board n → Prop) (i : Bool) :=
  ∀ A, C A → Reach (ordinary β) A → Via β A i

def commonForm (f : Statement s (Fin a)) : Form (Raw (s+1) a) :=
  let i := atom none
  let t := atom (some (.inl (rightIdx s 0)))
  let g := f.rename (fun v => some (bothMap (leftIdx 1) id v))
  yes (either i t) (either (neg i) (either (neg t) g))

theorem common_size (f : Statement s (Fin a)) :
    (commonForm f).size=f.size+12 := by
  simp only [commonForm,yes,either,neg,size,rename_size]
  omega

theorem common_iff (f : Statement s (Fin a)) (q : Bits (s+1)) (i : Bool) (y : Bits a) :
    Directed (commonForm f) q (i,y) ↔
      if i then tailPart s 1 q 0=false ∨ Holds f (headPart s 1 q) y
      else tailPart s 1 q 0=true := by
  have same : (fun v => rawInput i q y (some (bothMap (leftIdx 1) id v)))=
      labels (headPart s 1 q) y := by
    funext v
    cases v <;> rfl
  simp only [Directed,commonForm,eval_yes,eval_either,eval_neg,eval_atom,rename_eval,same,
    show rawInput i q y none=i from rfl,
    show rawInput i q y (some (.inl (rightIdx s 0)))=tailPart s 1 q 0 from rfl]
  cases i <;> simp [Holds]

def defaultDir (s : Nat) (q : Bits (s+1)) := !(tailPart s 1 q 0)

theorem common_default (f : Statement s (Fin a)) (q : Bits (s+1)) :
    Directed (commonForm f) q (defaultDir s q,zeros a) := by
  rw [common_iff]
  cases e : tailPart s 1 q 0 <;> simp [defaultDir,e]

theorem fullCube {d : Bits s → Board n} (g : Gates d) (ok : ∀ z, Perm (d z)) :
    Cube d (Filled (d (zeros s)) (d (ones s))) := by
  refine ⟨g.one,fun z => ⟨ok z,g.change ?_⟩,fun _ c => ⟨_,g.rebuild c⟩⟩
  intro i
  cases h : z i <;> simp [h,zeros,ones]

theorem fullSlots {d : Bits s → Board n} (g : Gates d) :
    Number (fun p => d (zeros s) p ≠ d (ones s) p) (3*s) := by
  have same (z : Bits s) : cat z (zeros 0)=z := by
    funext i
    exact catL z (zeros 0) i
  have v := g.size (s:=s) (m:=0) (zeros 0)
  simpa only [same] using v

namespace Steering
variable {f : Statement s (Fin a)} (d : Steering (commonForm f))

def allBoards {f : Form (Raw s a)} (u : Steering f) :=
  Filled (u.panel.board (zeros s)) (u.panel.board (ones s))

theorem allReach {f : Form (Raw s a)} (u : Steering f) (h : Feasible (Directed f)) :
    Cube u.panel.board u.allBoards ∧
    ∀ A, u.allBoards A → Reach u.panel.rule A ∧ A u.panel.blank=u.panel.blank := by
  have cube := fullCube u.panel.gates (fun z => closedPerm (u.embed.reach h z))
  refine ⟨cube,?_⟩
  intro A ok
  obtain ⟨z,rfl⟩ := cube.onto A ok
  exact ⟨(u.ordinaryEmbed h).reach h z,closedHole (u.embed.reach h z)⟩

theorem constantLength (z : Bits (s+1)) :
    Exact d.panel.rule (d.panel.board z) d.base ∧
      Via d.panel.blank (d.panel.board z) (defaultDir s z) := by
  have sat := common_default f z
  have h : Feasible (Directed (commonForm f)) := ⟨_,_,sat⟩
  have cost := ((d.ordinaryEmbed h).exact h z 0).mpr
    ⟨⟨z,_,sat,ham_refl _⟩,fun _ _ _ => Nat.zero_le _⟩
  exact ⟨by simpa using cost,(d.via_zero z ⟨_,sat⟩ _).mpr ⟨_,sat⟩⟩

theorem commonAt (i : Bool) : Common d.panel.blank d.allBoards i ↔
    i=true ∧ ∀ x, ∃ y, Holds f x y := by
  have h : Feasible (Directed (commonForm f)) := ⟨_,_,common_default f (zeros _)⟩
  obtain ⟨cube,reach⟩ := d.allReach h
  constructor
  · intro go
    have point (z : Bits (s+1)) : ∃ y, Directed (commonForm f) z (i,y) :=
      (d.via_zero z ⟨_,common_default f z⟩ i).mp
        (go _ (cube.ok z) (reach _ (cube.ok z)).1)
    have dir : i=true := by
      obtain ⟨_,ok⟩ := point (cat (zeros s) zero1)
      cases i
      · simp [common_iff,zero1,bit] at ok
      rfl
    refine ⟨dir,?_⟩
    intro x
    obtain ⟨y,ok⟩ := point (cat x one1)
    exact ⟨y,by simpa [common_iff,dir,one1,bit] using ok⟩
  rintro ⟨rfl,yes⟩ A ok _
  obtain ⟨z,rfl⟩ := cube.onto A ok
  obtain ⟨y,t⟩ := yes (headPart s 1 z)
  exact (d.via_zero z ⟨_,common_default f z⟩ true).mpr
    ⟨y,(common_iff _ _ _ _).mpr (Or.inr t)⟩

end Steering

theorem actualCommon (f : Statement s (Fin a)) (d : Steering (commonForm f)) :
    let u := d.panel
    let C := d.allBoards
    (Common u.blank C true ↔ ∀ x, ∃ y, Holds f x y) ∧
    ((∃ i, Common u.blank C i) ↔ ∀ x, ∃ y, Holds f x y) ∧
    Number C (2^(s+1)) ∧
    Number (fun p => u.board (zeros _) p ≠ u.board (ones _) p) (3*(s+1)) ∧
    ∀ A, C A → Reach u.rule A ∧ A u.blank=u.blank ∧ Exact u.rule A u.base := by
  obtain ⟨cube,reach⟩ := d.allReach ⟨_,_,common_default f (zeros _)⟩
  refine ⟨by simp only [d.commonAt,true_and],?_,cube.countAll,fullSlots d.panel.gates,?_⟩
  · exact ⟨fun ⟨_,ok⟩ => ((d.commonAt _).mp ok).2,
      fun t => ⟨true,(d.commonAt _).mpr ⟨rfl,t⟩⟩⟩
  intro A ok
  obtain ⟨z,rfl⟩ := cube.onto A ok
  exact ⟨(reach _ ok).1,(reach _ ok).2,(d.constantLength z).1⟩

#print axioms common_size
#print axioms common_iff
#print axioms Steering.constantLength
#print axioms Steering.commonAt
#print axioms actualCommon
end PuzzleLogic
