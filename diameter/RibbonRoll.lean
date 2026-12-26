-- SPDX-License-Identifier: MIT
-- 右移与回填。先用递归把主动带延长到下框，回程按相反层序落定被动带的四段。
import RibbonBook
namespace Weave
open RibbonLayout
variable {X C : Type} {j : Job X C} {t c i : Nat} {p : Tip C} {z x y : Tag C}
  {l r : List (Band C)}

theorem roll_nil (h : Roll (Connected j.u j.cs) i p z []) :
    Connected j.u j.cs p (.cap z) := by cases h; assumption

theorem roll_cons (h : Roll (Connected j.u j.cs) i p z ((x,y)::r)) :
    Connected j.u j.cs p (.pivot i) ∧
    Connected j.u j.cs (.cap x) (.cap (.wing i 3)) ∧
    Roll (Connected j.u j.cs) (i+1) (.pivot i) z r := by
  cases h
  exact ⟨by assumption,by assumption,by assumption⟩

def closeFour (h : i < j.cs.length)
    (e : Connected j.u j.cs (.cap x) (.cap (.wing i 3)))
    (b : Closed j (l ++ (splitKeys i (x,y) ++ r)) t c) :
    Closed j (l ++ (.wing i 0,y)::r) (t+4) c := by
  let a : Closed j (l ++ (.wing i 3,.wing i 2)::(.wing i 2,.wing i 1)::
      (.wing i 1,.wing i 0)::(.wing i 0,y)::r) (t+1) c :=
    Closed.push (l := l) (v := (x,.wing i 3)) b (road_bundle e)
  let q := a.push (inner_bundle h 2)
  let u := q.push (inner_bundle h 1)
  exact u.push (inner_bundle h 0)

def runRow {i c : Nat} {p : Tip C} (l r : List (Band C)) (h : Roll (Connected j.u j.cs) i p z r)
    (b : Open j (l ++ r) t c p z) :
    Closed j (l ++ lower i r) (t + 4*r.length) (c+r.length) :=
  match r with
  | [] => b.finish (road_bundle (roll_nil h))
  | (x,y)::r => by
    have h0 := roll_cons h
    let a := b.extend i (road_bundle h0.1)
    let q : Open j ((l ++ splitKeys i (x,y)) ++ r) t (c+1) (.pivot i) z :=
      a.resize (List.append_assoc ..).symm rfl rfl
    let w := runRow (l ++ splitKeys i (x,y)) r h0.2.2 q
    let u := closeFour (l := l) (r := lower (i+1) r) (y := y)
      (road_index j.schedule h0.1) h0.2.1 (w.resize (List.append_assoc ..) rfl rfl)
    exact u.resize rfl (by simp only [List.length_cons]; omega)
      (by simp only [List.length_cons]; omega)

def runPhase (l r : List (Band C)) (h : Roll (Connected j.u j.cs) i (.cap x) z r)
    (b : Closed j (l ++ (x,z)::r) t c) :
    Closed j (l ++ lower i r) (t + 1 + 4*r.length) (c+r.length) :=
  runRow l r h b.connect
end Weave

