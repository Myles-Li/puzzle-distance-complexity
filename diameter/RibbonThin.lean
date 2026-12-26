-- SPDX-License-Identifier: MIT
-- 主框和交换带实际只占线性宽度。逐点计数把总长从正方形的四次界压到三次界。
import RibbonBudget
namespace Weave
open TileCharge RibbonLayout Frame

def narrow (m c : Nat) (p : Cell) :=
  p.1 < 231 + 100*(m:Int) ∧ p.2 < 361 + 400*(c:Int)

variable {X C : Type} {u : FrameSpec X C} {z : Cell} {e : FrameArc X C}
    {a : Axes u} {n : Nat}

theorem form_thin (h : Zone a n z e) : narrow u.columns n z := by
  unfold narrow
  cases h with
  | beginAt => unfold yTop at *; omega
  | above x =>
    have := group_bounds a x
    simp only [yTop,U] at *
    omega
  | corner => simp only [yBottom,U,H] at *; omega
  | flat q =>
    have := horizontal_info a n q
    simp only [yTop,yBottom,H,U] at *
    omega
  | post t b =>
    have := pillar_bound a t b
    simp only [yBottom,U,H] at *
    omega
  | below j =>
    have h₂ : branchIn (u:=u) (j,.a)≤U u.columns := (pillar_bound a (j,.a) true).2
    simp only [yBottom,H,U] at *
    omega

variable [DecidableEq X] [DecidableEq C]
theorem frame_thin (a : Axes u) (n : Nat) (h : (route a n e).Has z) : narrow u.columns n z := by
  rcases classify a n h with ⟨_,rfl|⟨v,rfl⟩⟩|s
  · simp [narrow,origin]; omega
  · have f := vertex_track a n v
    simp only [yTop,yBottom,H,U] at f
    unfold narrow
    omega
  exact form_thin s

variable {cs : List Nat}
theorem scene_thin (a : Axes u) (n : Nat) (len : cs.length = n)
    (g : Bridge.Schedule u.columns cs) {r : Scene.Piece X C}
    (ok : r.ok u.columns cs.length)
    (h : (Scene.line (Frame.drawing a n) cs r).Has z) : narrow u.columns cs.length z := by
  subst n
  cases r with
  | frame e => exact frame_thin a cs.length h
  | box i t =>
    have hz : core i (Bridge.col cs i) z := Core.bounds h
    have q := Bridge.core_limits g ok.1 hz
    simp only [narrow,yBottom,H] at q ⊢
    omega
  | bridge s k =>
    have q := Bridge.full_body (k:=k) (s:=s) (p:=z) g ok h
    have x := q.xmax
    have y := q.ymax
    simp only [narrow,yBottom,H] at y ⊢
    omega

open DirectedTRVB Drawing
def rectangle (m n : Nat) : List Cell :=
  gather (fun x : Nat => (indices n).map (fun y : Nat => ((x:Int),(y:Int)))) (indices m)

theorem rect_size (m n : Nat) : (rectangle m n).length = n*m := by
  unfold rectangle
  rw [len_gather (n:=n) _ (fun x => by simp [indices_len]),indices_len]

variable {W : Type} {d : Digraph W} {g : Drawing W} {r : Int} {m c : Nat}

theorem rect_mem (h : InBox r z) (s : narrow m c z) :
    z ∈ rectangle (231+100*m) (361+400*c) := by
  have x := Int.toNat_of_nonneg h.1
  have y := Int.toNat_of_nonneg h.2.2.1
  unfold narrow at s
  apply mem_gather.mpr
  refine ⟨z.1.toNat,indices_mem.mpr (by omega),?_⟩
  exact List.mem_map.mpr ⟨z.2.toNat,indices_mem.mpr (by omega),Prod.ext x y⟩

def Thin (g : Drawing W) (m c : Nat) :=
  ∀ e p, (g.edge e).Has p → narrow m c p

theorem thin_vertex (h : g.Valid d r) (thin : Thin g m c) (v : Cubic.Point W) :
    narrow m c (g.loc v) := by
  have ender (e : Cubic.Link W) : narrow m c (g.loc (Cubic.dst d e)) := by
    rw [←h.tail e]
    exact thin e _ (Path.has_finish _)
  obtain ⟨v,b⟩ := v
  cases b
  · have q := ender (.free (d.entering v false))
    change narrow m c (g.loc (d.target (d.entering v false),false)) at q
    rw [d.correct] at q
    exact q
  exact ender (.rigid v)

theorem occupied_small (h : g.Valid d r) (thin : Thin g m c) (u : Enum W) :
    (occupied g u).length ≤ (361+400*c)*(231+100*m) := by
  rw [←rect_size]
  apply within_count (h.occupied_clean u)
  intro p hp
  apply rect_mem (h.occupied_bound u p hp)
  rcases List.mem_cons.mp hp with rfl|b
  · simp [narrow,origin]; omega
  rcases mem_plus.mp b with b|b
  · obtain ⟨w,_,rfl⟩ := List.mem_map.mp b
    exact thin_vertex h thin w
  obtain ⟨e,_,he⟩ := mem_gather.mp b
  exact thin e p (interior_has (mids_interior he))

theorem charge (h : g.Valid d r) (thin : Thin g m c) (u : Enum W) :
    totalLength g u ≤ (361+400*c)*(231+100*m) + u.seq.length := by
  rw [←h.occupied_total u]
  exact Nat.add_le_add_right (occupied_small h thin u) _


theorem Joined.thin {j : Job X C} {t c : Nat} (b : Joined j t c)
    (a : Axes j.u) (n : Nat) (len : j.cs.length = n) :
    Thin (b.diagram (Frame.drawing a n)) j.u.columns j.cs.length := by
  intro e p hp
  have h : (Frame.drawing a n).Valid j.u j.cs.length := by
    rw [len]
    exact Frame.valid _ _
  exact scene_thin a n len j.schedule (b.used h e) (Route.has.mp hp)

end Weave

namespace AIG.Frame
open Weave RibbonLayout DirectedTRVB
variable {I G : Type} [DecidableEq I] [DecidableEq G]
    (d : Circuit I G) (is : Enum I) (gs : Enum G) (z : I)

theorem thin_of_assembly (b : Assembly d is gs z) :
    Thin (fromAssembly d is gs z b).map (AIG.ports is gs) (grid d is gs z).length := by
  have k := b.thin (RibbonLayout.Frame.aigAxes d is gs z)
    (grid d is gs z).length (grid_count d is gs z)
  rw [number,grid_count] at k
  exact k

theorem thin :
    Thin (blueprint d is gs z).map (AIG.ports is gs) (grid d is gs z).length :=
  thin_of_assembly d is gs z (assembly d is gs z)

def total (b : Blueprint d is gs z) := Drawing.totalLength b.map b.names

theorem total_bound :
    let m := AIG.ports is gs
    let c := (grid d is gs z).length
    let b := blueprint d is gs z
    total d is gs z b ≤ (361+400*c)*(231+100*m) + b.names.seq.length :=
  charge (blueprint d is gs z).ok (thin d is gs z) (blueprint d is gs z).names

theorem total_cubic :
    let m := AIG.ports is gs
    let b := blueprint d is gs z
    total d is gs z b + 1 ≤
      (361 + 200*(m*m))*(231+100*m) + originals is gs + 10*(m*m) := by
  have upper {T m c n r : Nat} (wire : T ≤ (361+400*c)*(231+100*m)+n)
      (cols : 2*c+m ≤ m*m) (pairs : n+1+6*m ≤ r+10*(m*m)) :
      T+1 ≤ (361+200*(m*m))*(231+100*m)+r+10*(m*m) := by
    have q := Nat.mul_le_mul_right (231+100*m) (show 361+400*c ≤ 361+200*(m*m) by omega)
    omega
  exact upper (total_bound d is gs z) (columns_bound d is gs z) (pairs_bound d is gs z)

end AIG.Frame
#print axioms AIG.Frame.thin
#print axioms AIG.Frame.total_cubic



