-- SPDX-License-Identifier: MIT
import GridMiddleCost
import GridWriter

/-!
显式滑步串。先运行线性大小的中心检测式，不查询原公式。
若是码字，翻转第一位，精确花 K+2 步。否则取原字，精确花 K 步。
两种情形都给出完整真实的复原路径，不需要原公式的见证。
-/
namespace Grid.Duo.Middle
open Physical PuzzleLogic SwitchCost
variable {q r d : Nat}

def flag (hd : 1≤d) (w : Code q d) :=
  Form.eval (rawInput false w (zeros 0)) (marker q 0 hd)

def alternative (hq : 1≤q) (hd : 1≤d) (w : Code q d) :=
  if flag hd w then flipBit (start hd (⟨0,hq⟩ : Fin q)) w else w

def route (f : Statement q (Fin r)) (hq : 1≤q) (hd : 1≤d) (w : Code q d) :=
  directPath (formula f hd) w (alternative hq hd w) (false,zeros r)

theorem flag_iff (hd : 1≤d) (w : Code q d) : flag hd w=true ↔ Matched hd w :=
  marker_eval hd w false (zeros 0)

theorem escape (hq : 1≤q) (hd : 1≤d) (w : Code q d) :
    ¬Matched hd (alternative hq hd w) ∧
    distance w (alternative hq hd w)=(if flag hd w then 1 else 0) := by
  unfold alternative
  split
  · rename_i e
    exact ⟨neighbor hd ((flag_iff hd w).mp e) _,flip_cost _ _⟩
  rename_i e
  exact ⟨fun a => e ((flag_iff hd w).mpr a),ham_refl w⟩

theorem route_ok (f : Statement q (Fin r)) (hq : 1≤q) (hd : 1≤d) (w : Code q d) :
    let o := offer f hd
    let qs := route f hq hd w
    o.rule.valid (plate f hd w) qs ∧
    qs.length=o.K+(if flag hd w then 2 else 0) ∧ OnlySide o.blank qs false := by
  obtain ⟨out,g⟩ := escape hq hd w
  obtain ⟨walk,len,only⟩ := directPath_ok (formula f hd) w _ _ (automatic f hd out)
  rw [g] at len
  refine ⟨⟨_,walk⟩,?_,only⟩
  change (route f hq hd w).length=(machine f hd).base+(if flag hd w then 2 else 0)
  unfold route machine
  rw [len]
  split <;> rfl

theorem seq_length (o : Offer) (qs : List (Pos o.n)) : o.rule.size qs=qs.length := rfl

theorem center_solution (f : Statement q (Fin r)) (hq : 1≤q) (hd : 1≤d)
    (x : Bits q) :
    let o := offer f hd
    let qs := route f hq hd (center d x)
    o.rule.valid (encoded f hd x) qs ∧ qs.length=o.K+2 ∧
    (Optimal o.rule (encoded f hd x) qs ↔ NoAnswer f x) := by
  intro o qs
  obtain ⟨valid,len,_⟩ := route_ok f hq hd (center d x)
  rw [if_pos ((flag_iff hd _).mpr (fits hd x))] at len
  refine ⟨valid,len,?_⟩
  have eq : o.rule.size qs=o.K+2 := (seq_length o qs).trans len
  have e : Exact o.rule (encoded f hd x) (o.K+2) ↔ NoAnswer f x :=
    (price f hq hd (center d x)).2.trans (no_center f hd x)
  rw [Optimal,eq,e]
  exact and_iff_right valid

theorem witnessed (f : Statement q (Fin r)) (hd : 1≤d) (x : Bits q) (y : Bits r)
    (t : Holds f x y) :
    let o := offer f hd
    let qs := directPath (formula f hd) (center d x) (center d x) (true,y)
    o.rule.valid (encoded f hd x) qs ∧ qs.length=o.K ∧ OnlySide o.blank qs true := by
  obtain ⟨walk,len,only⟩ := directPath_ok (formula f hd) (center d x) _ (true,y)
    ((at_center f hd x y).mpr t)
  rw [ham_refl,Nat.mul_zero,Nat.add_zero] at len
  exact ⟨⟨_,walk⟩,len,only⟩

#print axioms flag_iff
#print axioms escape
#print axioms route_ok
#print axioms center_solution
#print axioms witnessed

end Grid.Duo.Middle
