-- SPDX-License-Identifier: MIT
-- 实例的逻辑相邻交换排程直接导出逐段实际道路证明，无额外接线承诺。
import RibbonRoadRoll
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
namespace Weave
open RibbonLayout.Bridge
variable {C : Type} {top bottom : Ribbon.Port C → Nat} {cs ys : List Nat}
  {m i c j h n : Nat} {u v w : Tip C} {a b : Bool}
variable {t z : Ribbon.Port C} {src dst l r : List (Ribbon.Port C)}
  {bs ls rs : List (Band C)} {xs : List (Ribbon.Swap (Ribbon.Port C))}
  {script : Ribbon.Script}

theorem tail_sweep (h : Ribbon.Align src dst script xs) (bot : BottomOrder bottom dst)
    (g : Along cs i (columns xs)) (f : Ready top m cs i (columns xs) 0 src bs) :
    Sweep (Road top bottom m cs) i script bs := by
  induction h generalizing bs i with
  | done => cases f; exact .done
  | @place l r z dst script q hn ih =>
    have cols : columns (Ribbon.row z l.length r++q)=spin l.length r.length++columns q := by
      unfold columns
      rw [List.map_append]
      exact congrArg (fun ys => ys++columns q) (row_spin z l.length r)
    rw [cols] at f g
    obtain ⟨left,tail,rfl,a,v⟩ := f.split
    rw [Nat.zero_add] at v
    cases v with
    | @cons _ u _ _ rs active pass =>
      have lenL := a.len
      have lenR := pass.len
      have nd : (l++r).length=dst.length :=
        hn.sizes.2.1.trans hn.sizes.2.2.1.symm
      have endAt := bot.head.trans nd.symm
      have schedule := schedule_of hn.moves
      rw [List.length_append] at endAt schedule
      obtain ⟨roll,low,along⟩ := phase g active pass endAt schedule
      have still := a.before (by omega)
      have rdy := still.append (by rw [Nat.zero_add]; exact low)
      have more := ih bot.tail along rdy
      have finished := Sweep.place (l:=left) roll
        (show Sweep (Road top bottom m cs) (i+rs.length) script (left++lower i rs) by
          rw [lenR]; exact more)
      rw [lenL,lenR] at finished
      exact finished

theorem sweep (h : Ribbon.Align src dst script xs)
    (t : TopOrder top src) (b : BottomOrder bottom dst) :
    Sweep (Road top bottom src.length (columns xs)) 0 script (src.map straight) :=
  tail_sweep h b (Along.start _) (initial t _)

theorem sweep_explicit (h : Ribbon.Align src dst script xs)
    (t : ∀ l z r, src=l++z::r → top z=l.length)
    (b : ∀ l z r, dst=l++z::r → bottom z+1+l.length=m)
    (m_eq : m=src.length) (c_eq : cs=xs.map Ribbon.Swap.col) :
    Sweep (Road top bottom m cs) 0 script (src.map straight) := by
  have nd : src.length=dst.length := h.sizes.2.1.trans h.sizes.2.2.1.symm
  subst m; subst cs
  apply sweep h t
  intro l z r e
  have g := b l z r e
  rw [e,List.length_append,List.length_cons] at nd
  omega

end Weave
#print axioms Weave.sweep
#print axioms Weave.sweep_explicit
#print axioms Weave.Road.forward
#print axioms Weave.Road.backward
