-- SPDX-License-Identifier: MIT
-- 两个独立的存在性问题使用同一变量类型。不同分支可取不同赋值，无需复制变量名空间。
import TileCliques
namespace TileNet.Double
open PuzzleLogic Physical TileCharge AIG
variable {I G : Type} {d : Circuit I G}

def Possible (l : Layers d) (r : I) (y : Bool) :=
  ∃ x, eval l x=true ∧ x r=y

def selector (f g : Form I) : Form (Option I) :=
  .op or (.op and (.atom none) (f.rename some))
    (.op (fun y t => !y && t) (.atom none) (g.rename some))

theorem selector_size (f g : Form I) : (selector f g).size=f.size+g.size+5 := by
  simp [selector,Form.size,Form.rename_size]
  omega

theorem select_eval (f g : Form I) (x : Option I → Bool) :
    (selector f g).eval x =
    if x none then f.eval (fun i => x (some i)) else g.eval (fun i => x (some i)) := by
  cases t : x none <;> simp [selector,Form.eval,Form.rename_eval,t]

variable [DecidableEq I]
open TileNet.Formula

def pin (f g : Form I) : vars (selector f g) :=
  entry none (variables (selector f g))

theorem query (q : Form I) (i : I) (hit : i∈variables q) (y : Bool) :
    Possible (chip q).schedule (entry i (variables q)) y ↔ ∃ x, sat q x ∧ x i=y := by
  constructor
  · rintro ⟨x,ok,t⟩
    rw [chip,Chip.compile_eval,compact,Form.rename_eval] at ok
    exact ⟨fun j => x (entry j (variables q)),ok,t⟩
  rintro ⟨x,ok,t⟩
  refine ⟨fill x (variables q),?_,(fill_ok _ _ hit _).trans t⟩
  rw [chip,Chip.compile_eval,compact,Form.rename_eval]
  exact (on_vars q _ x (fun j h => fill_ok _ _ h _)).trans ok

theorem selector_ok (f g : Form I) (y : Bool) :
    Possible (chip (selector f g)).schedule (pin f g) y ↔
      (if y then ∃ x, sat f x else ∃ x, sat g x) := by
  have hit : none∈variables (selector f g) := by simp [selector,variables]
  rw [pin,query _ _ hit]
  constructor
  · rintro ⟨x,ok,bit⟩
    rw [sat,select_eval,bit] at ok
    cases y <;> exact ⟨_,ok⟩
  intro ok
  cases y with
  | false =>
    obtain ⟨x,p⟩ := ok
    exact ⟨Guard.extend false x,by rw [sat,select_eval]; exact p,rfl⟩
  | true =>
    obtain ⟨x,p⟩ := ok
    exact ⟨Guard.extend true x,by rw [sat,select_eval]; exact p,rfl⟩

#print axioms selector_size
#print axioms selector_ok
end TileNet.Double

