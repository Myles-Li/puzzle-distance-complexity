-- SPDX-License-Identifier: MIT
-- 一个主动带连续向右交换，逐次开启左右出口，尾段落入已经锁定的下框列。
import RibbonReady
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
namespace Weave
open RibbonLayout.Bridge
variable {C : Type} {top bottom : Ribbon.Port C → Nat} {cs ys : List Nat}
  {m i c j h n : Nat} {u v w : Tip C} {a b : Bool}
variable {t z : Ribbon.Port C} {src dst l r : List (Ribbon.Port C)}
  {bs ls rs : List (Band C)} {xs : List (Ribbon.Swap (Ribbon.Port C))}
  {script : Ribbon.Script}

theorem phase (g : Along cs i (spin c r.length++ys))
    (start : Feeds top m cs i (spin c r.length++ys) c u)
    (pass : Ready top m cs i (spin c r.length++ys) (c+1) r rs)
    (goal : bottom z=c+r.length) (later : Schedule (c+r.length) ys) :
    Roll (Road top bottom m cs) i u (.frame z) rs ∧
    Ready top m cs (i+r.length) ys c r (lower i rs) ∧
    Along cs (i+r.length) ys := by
  induction r generalizing c i u rs with
  | nil =>
    cases pass
    exact ⟨.stop (start.finish later goal),.nil _,g⟩
  | cons x r ih =>
    have len : c+(x::r).length=c+1+r.length := by simp; omega
    rw [len] at goal later
    change Along cs i (c::(spin (c+1) r.length++ys)) at g
    change Feeds top m cs i (c::(spin (c+1) r.length++ys)) c u at start
    change Ready top m cs i (c::(spin (c+1) r.length++ys)) (c+1) (x::r) rs at pass
    cases pass with
    | @cons _ head _ _ tail b v =>
      have active : Feeds top m cs (i+1) (spin (c+1) r.length++ys) (c+1) (.pivot i) :=
        g.exit true
      have passive : Feeds top m cs (i+1) (spin (c+1) r.length++ys) c (.cap (.wing i 0)) :=
        g.exit false
      obtain ⟨roll,next,ag⟩ := ih g.step active (v.beyond (by omega)) goal later
      rw [show i+(x::r).length=i+1+r.length by simp; omega]
      exact ⟨.step start.active b.passive roll,.cons (passive.before (by omega)) next,ag⟩

end Weave
#print axioms Weave.phase
