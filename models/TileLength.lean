-- SPDX-License-Identifier: MIT
-- 实盘上参考解长度的二次界。每个小方块占用四个互异格，线路计费项由边长定标吸收。
import TileStandard
namespace TileNet.Frame
open AIG Physical PuzzleLogic TileCharge DirectedTRVB
variable {n m s : Nat} {a : Tiles.Map} {A : Board n} {β : Pos n}
    {I G B : Type} [DecidableEq I] [DecidableEq G] [DecidableEq B]
    {d : Circuit I G} {is : Enum I} {gs : Enum G} {f : ArcNet.Network B}
    {φ : Vertex I G → B} {z : I} {bias : Nat}
    {p : AIG.Frame.Program d is gs z f φ} {pick : Fin m → I}
    {one : Marked.Injective pick} {seed : SwitchCost.Bits m}

theorem footprint (ms : List Mark) : (coverList ms).length=4*ms.length := by
  induction ms with
  | nil => rfl
  | cons x xs ih =>
    simp only [coverList,List.length_append,ih,List.length_cons]
    rw [show x.labels.length=4 from rfl]
    omega

theorem capacity {r : RootPlan} (h : RootStatic r β A) : 4*r.marks.length≤n*n := by
  rw [← footprint,← grid_count 0 0]
  refine subset_length _ _ h.unique ?_
  intro x hx
  obtain ⟨t,mem,lab⟩ := cover_parts _ x hx
  obtain ⟨ha,hb,hd,hg⟩ := squareSites (h.square _ mem)
  have used : Upper.On n x := by
    simp only [Mark.labels,List.mem_cons,List.not_mem_nil,or_false] at lab
    rcases lab with rfl|rfl|rfl|rfl <;> assumption
  obtain ⟨u,rfl⟩ := used
  rw [grid_mem]
  simp only [emb]
  omega

theorem side_pos (localOK : a.Verified (s:Int) P Q) : 0<s := by
  obtain ⟨i,ray,_⟩ := (localOK.root false).1
  obtain ⟨_lo,_hi,_⟩ := (localOK.shape _ i _ _ ray).1
  omega

theorem Printed.length_scale (h : Printed p pick one bias seed a (span (AIG.Frame.data p) m s))
    (pos : 0<s) : 1300*h.kit.plan.allowance≤span (AIG.Frame.data p) m s := by
  let fee := h.kit.plan.allowance
  change 1300*fee≤20*(fee+100)*(65*s)+17
  have tmp := Nat.mul_le_mul_left (20*(fee+100)) (Nat.le_mul_of_pos_right 65 pos)
  omega

theorem cap_bound {r : RootPlan} (h : RootStatic r β A) (rate : 1300*r.allowance≤n) :
    1300*r.limit≤1950*(n*n)+2*n ∧ r.limit≤2*(n*n) := by
  have room := capacity h
  have small : n≤n*n := Nat.le_mul_of_pos_right n (Nat.lt_of_le_of_lt (Nat.zero_le _) β.1.isLt)
  unfold RootPlan.limit RootPlan.base
  omega

theorem Printed.length_limit
    (h : Printed p pick one bias seed a (span (AIG.Frame.data p) m s))
    (pos : 0<s) :
    let N := span (AIG.Frame.data p) m s
    1300*h.kit.plan.limit≤1950*(N*N)+2*N ∧ h.kit.plan.limit≤2*(N*N) :=
  cap_bound (h.placed.static (β:=origin (AIG.Frame.data p) m s) rfl) (h.length_scale pos)

#print axioms capacity
#print axioms cap_bound
#print axioms Printed.length_limit
end TileNet.Frame
