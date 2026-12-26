-- SPDX-License-Identifier: MIT
-- 对折返主圈保留每带全部连续编号，从而能提取与任一入口相关的一整段局部路径。
import PayerRed
import PayerSpan
open ClearRows
namespace Geo.Comb
open Payer
set_option maxHeartbeats 1200000
variable {k h j i : Nat} {p : XY}
theorem red_spans (lo : 1≤k) (h : Nat) :
    ∃ a : Arc (6,4) (6,8*(h:Int)+5),
      (∀ v, a.Has v → redBody k h v) ∧
      ∀ j, j≤h → (redStrip j lo).Span a := by
  induction h with
  | zero =>
    refine ⟨redStrip 0 lo,?_,?_⟩
    · intro v hv
      have := redStrip_mem (j:=0) (lo:=lo) hv
      unfold redBody
      omega
    intro j hj
    have eq : j=0 := by omega
    subst j
    exact Arc.Span.self _
  | succ h ih =>
    obtain ⟨a,shape,steps⟩ := ih
    let bridge := Arc.detour 5 4 (8*(h:Int)+5) (8*(h:Int)+12) (by decide) (by omega)
    let band := redStrip (h+1) lo
    have limits (v) (mem : bridge.Has v) : 4≤v.1 ∧ v.1≤5 ∧
        8*(h:Int)+5≤v.2 ∧ v.2≤8*(h:Int)+12 ∧ (v.1=5 → v.2%8=4 ∨ v.2%8=5) := by
      have p := Arc.detour_has (x:=5) (y:=4) (s:=8*(h:Int)+5) (t:=8*(h:Int)+12)
        (by decide) (by omega) mem
      unfold Arc.between at p
      omega
    have off : a.Apart bridge := by
      intro v hv hv'
      have l := shape v hv
      have b := limits v hv'
      unfold redBody at l
      omega
    let old := a.cat bridge (by simp [Adj]) off
    have clear : old.Apart band := by
      intro v hv m
      have b := redStrip_mem (j:=h+1) (lo:=lo) m
      rcases Arc.has_cat.mp hv with left|right
      · have l := shape _ left
        unfold redBody at l
        omega
      have l := limits _ right
      omega
    let whole := old.cat band (by simp [Adj];omega) clear
    refine ⟨whole,?_,?_⟩
    · intro v mem
      rcases Arc.has_cat.mp mem with prior|higher
      · rcases Arc.has_cat.mp prior with lower|joint
        · have s := shape _ lower
          unfold redBody at s ⊢
          omega
        have s := limits _ joint
        unfold redBody
        omega
      have s := redStrip_mem (j:=h+1) (lo:=lo) higher
      unfold redBody
      omega
    intro j hj
    by_cases e : j=h+1
    · subst j
      exact Arc.Span.right (Arc.Span.self _)
    exact Arc.Span.left (Arc.Span.left (steps j (by omega)))

#print axioms red_spans

theorem red_tracks (lo : 1≤k) (h : Nat) :
    ∃ a : Arc (6,4) (5,4), (∀ v, a.Has v → red k h v) ∧
      ∀ j, j≤h → (redStrip j lo).Span a := by
  obtain ⟨a,shape,steps⟩ := red_spans lo h
  let cap := Arc.detour 5 2 (8*(h:Int)+5) 4 (by decide) (by omega)
  have limits (v) (mem : cap.Has v) : 2≤v.1 ∧ v.1≤5 ∧ 4≤v.2 ∧ v.2≤8*(h:Int)+5 ∧
      (v.1=2 ∨ v.2=4 ∨ v.2=8*(h:Int)+5) := by
    have p := Arc.detour_has (x:=5) (y:=2) (s:=8*(h:Int)+5) (t:=4) (by decide) (by omega) mem
    unfold Arc.between at p
    omega
  have off : a.Apart cap := by
    intro v hv mem
    have m := limits v mem
    have l := shape _ hv
    unfold redBody at l
    omega
  refine ⟨a.cat cap (by simp [Adj]) off,?_,fun j hj => Arc.Span.left (steps j hj)⟩
  intro v hv
  rcases Arc.has_cat.mp hv with old|endPart
  · have s := shape _ old
    unfold redBody at s
    unfold red
    omega
  have s := limits _ endPart
  unfold red
  omega

#print axioms red_tracks

end Geo.Comb
