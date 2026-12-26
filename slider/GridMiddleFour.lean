-- SPDX-License-Identifier: MIT
import GridMiddleGap

/-!
四个自由位，十六张补全，左右表只差十二格。指定两个真实补全
相差六格，分别配有可显式写出的最短解。低费用图的直径恒为四，
指定两点的最低编辑次数为二或四。
-/
namespace Grid.Duo.Middle.Four
open Physical PuzzleLogic SwitchCost
open Small (once)
variable {r : Nat}

def image (g : Form (Fin r)) := offer (lift g) once
def leftBoard (g : Form (Fin r)) : Board (image g).n := plate (lift g) once startWord
def rightBoard (g : Form (Fin r)) : Board (image g).n := plate (lift g) once endWord

def certificate (g : Form (Fin r)) (w : Code 2 1) :=
  route (lift g) (by decide) once w

theorem known (g : Form (Fin r)) (w : Code 2 1) (out : ¬Matched once w) :
    let o := image g
    let qs := certificate g w
    let A := plate (lift g) once w
    o.fill A ∧ Optimal o.rule A qs ∧ qs.length=o.K := by
  obtain ⟨path,len,_⟩ := route_ok (lift g) (by decide) once w
  have off : flag once w≠true := fun e => out ((flag_iff _ _).mp e)
  rw [if_neg off,Nat.add_zero] at len
  have p := (price (lift g) (by decide) once w).1.mpr (fun hit => out hit.1)
  exact ⟨(output (lift g) once).2.2.ok w,
    (p.optimal path).mpr ((seq_length _ _).trans len),len⟩

theorem size (g : Form (Fin r)) : (image g).n≤degreeFive 4 r (g.size+26) := by
  have h := (output (lift g) once).1
  rw [lift,Form.rename_size] at h
  exact h

theorem dimensions (g : Form (Fin r)) :
    let o := image g
    Number o.fill 16 ∧ Number (fun i => o.left i≠o.right i) 12 ∧
    Number (fun i => leftBoard g i≠rightBoard g i) 6 := by
  have h := board_count (lift g) once
  have p := printed (lift g) once startWord endWord
  rw [gap] at p
  exact ⟨h.1,h.2,p⟩

theorem diameter (g : Form (Fin r)) :
    let o := image g
    (∀ A B, o.fill A → o.fill B → Exact o.rule A o.K → Exact o.rule B o.K →
      ∃ k, k≤4 ∧ Edits o o.K A B k) ∧ Edits o o.K o.left o.right 4 ∧
      ∀ L j, Edits o L o.left o.right j → 4≤j := by
  have h := geometry (lift g) (by decide) once (by decide)
  refine ⟨?_,h.2⟩
  intro A B a b l m
  obtain ⟨_,k,_,lim,path,_⟩ := h.1 A B a b l m
  exact ⟨k,lim,path⟩

theorem cheapest (g : Form (Fin r)) :
    let o := image g
    (Edits o o.K (leftBoard g) (rightBoard g) 2 ↔ SAT g) ∧
    (Length g 2 ↔ SAT g) ∧ (Length g 4 ↔ ¬SAT g) :=
  ⟨costs_two g,shortest g⟩

#print axioms known
#print axioms size
#print axioms dimensions
#print axioms diameter
#print axioms cheapest

end Grid.Duo.Middle.Four
