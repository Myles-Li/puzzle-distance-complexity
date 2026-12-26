-- SPDX-License-Identifier: MIT
-- 给定解中可一次选定一个状态，与一切更短解上的每个状态均至少相距 (1-o(1))n。
-- 反向也同样成立。配对同一必经格时，距离下界加倍。
import TileDistant
namespace TileNet.Separation
open PuzzleLogic TileCharge Physical
variable {n : Nat} {β p q z : Pos n} {A B C : Board n} {w u : List (Pos n)}

def Apart (β : Pos n) (B : Board n) (p : Pos n) (C : Board n) (q : Pos n) (d : Nat) :=
  ∀ x, Walk β B p x C q → β∈p::x ∧ d≤x.length

theorem back_mem (s : List (Pos n)) : β ∈ s.reverse ↔ β ∈ s := by
  have inj (l : List (Pos n)) : emb β ∈ l.map emb ↔ β∈l := by
    constructor
    · intro h
      obtain ⟨p,hp,eq⟩ := List.mem_map.mp h
      exact (emb_inj eq : p=β) ▸ hp
    exact fun h => List.mem_map.mpr ⟨β,h,rfl⟩
  rw [← inj,← inj s,← List.reverse_map,mem_rev]

theorem Through.symm (h : Through β B p C q) : Through β C q B p := by
  intro x t
  obtain ⟨y,rev,eq,_⟩ := t.reverse
  obtain ⟨mem,len⟩ := h y rev
  rw [eq,back_mem] at mem
  have count := congrArg List.length eq
  simp only [List.length_cons,List.length_reverse] at count
  exact ⟨mem,by unfold MD at *; omega⟩

theorem Through.apart (h : Through β B p C q) :
    Apart β B p C q (MD (emb β) (emb p)) := by
  intro x t
  obtain ⟨mem,len⟩ := h x t
  exact ⟨mem,by unfold MD at *; omega⟩

def DistantFrom (β : Pos n) (A : Board n) (w : List (Pos n))
    (B : Board n) (z : Pos n) (d : Nat) :=
  ∀ q C, At β A w C q → Apart β B z C q d

def Separated (β : Pos n) (A : Board n) (w : List (Pos n)) (s : Nat) :=
  ∃ z B d, A z≠z ∧ d=MD (emb β) (emb z) ∧ Formula.Large s n d ∧ Mid β A w B z ∧
    (∀ u, (ordinary β).valid A u → 2*d≤u.length) ∧
    ∀ u, (ordinary β).valid A u → u.length<w.length →
      DistantFrom β A u B z d ∧ ∃ C, Mid β A u C z ∧ DistantFrom β A w C z d ∧
        Apart β B z C z (2*d)

theorem common {H : Prop} (h : Frame.Witness β A w H) {s : Nat} (wrong : A z≠z)
    (bound : Formula.Large s n (MD (emb β) (emb z))) :
    Separated β A w s := by
  obtain ⟨B,mid⟩ := mid_of_wrong ((move_iff h.blank _).mp h.solution) wrong
  refine ⟨z,B,_,wrong,rfl,bound,mid,?_,?_⟩
  · intro u good
    have walk := (move_iff h.blank _).mp good
    have steps := via walk z (walk.changed (Ne.symm wrong))
    unfold MD at *
    omega
  intro u good short
  obtain ⟨C,other⟩ := mid_of_wrong ((move_iff h.blank _).mp good) wrong
  refine ⟨fun _ _ t => (all_crossings h good short mid.at_path t).apart,C,other,
    fun _ _ t => (all_crossings h good short t other.at_path).symm.apart,?_⟩
  intro x t
  obtain ⟨mem,len⟩ := all_crossings h good short mid.at_path other.at_path x t
  exact ⟨mem,by unfold MD at *; omega⟩

end TileNet.Separation
namespace TileNet.Formula
open PuzzleLogic Physical TileCharge Separation
variable {I : Type} [DecidableEq I] (q : Form I)

theorem linear_isolation :
    let r := (puzzle q).restore
    Separated r.blank r.board r.path q.size := by
  obtain ⟨_,wrong,bound⟩ := corner_distance q
  exact common (guarantee q).1 wrong bound

theorem has_improvement :
    let r := (puzzle q).restore
    (∃ u, (ordinary r.blank).valid r.board u ∧ u.length<r.path.length) ↔ ∃ x, sat q x := by
  have w := (guarantee q).1
  refine ⟨?_,?_⟩
  · rintro ⟨u,good,short⟩
    exact w.within.mp ⟨u,good,by
      have close := (w.gap u good short).1
      change u.length≤_
      omega⟩
  intro yes
  obtain ⟨u,good,len⟩ := w.within.mpr yes
  have pos := w.size.1
  change u.length≤_ at len
  exact ⟨u,good,by omega⟩

#print axioms linear_isolation
#print axioms has_improvement
end TileNet.Formula



