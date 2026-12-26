-- SPDX-License-Identifier: MIT
-- 零偏置且没有可见探针时，所有接受赋值共享同一费用。保底赋值与真实赋值分别从两个方向出入。
import TileTie
namespace TileNet.Frame.Printed
open Physical PuzzleLogic AIG DirectedTRVB SwitchCost
variable {I G B : Type} [DecidableEq I] [DecidableEq G] [DecidableEq B]
    {d : Circuit I G} {is : Enum (Option I)} {gs : Enum (Option G)}
    {f : ArcNet.Network B} {φ : Vertex (Option I) (Option G) → B}
    {p : AIG.Frame.Program (Guard.circuit d) is gs none f φ}
    {pick : Fin 0 → Option I} {one : Marked.Injective pick} {seed : Bits 0}
    {n : Nat} {a : Tiles.Map}
    (h : Printed p pick one 0 seed a n)
    (l : Layers d) {β : Pos n} {u w : List (Pos n)}

theorem equal_price (x : Option I → Bool) :
    h.price x=Grid.rawCost h.kit false 0 := by
  have no := (zero_iff seed (fun j => x (pick j))).mpr (fun j => Fin.elim0 j)
  rw [h.cost_parts,no]
  simp

theorem free_best (home : emb β=corner0) (legal : Walk β (h.board β) β u id β)
    {x : Option I → Bool} (ok : eval (Guard.layers l) x=true) (size : u.length=h.price x) :
    ShortestClosed β (h.board β) u := by
  refine ⟨legal,?_⟩
  intro v good
  by_cases short : v.length≤h.kit.plan.limit
  · obtain ⟨y,_,le,_⟩ := h.decode (Guard.layers l) home good short
    rw [h.equal_price] at le
    rw [size,h.equal_price]
    exact le
  exact Nat.le_trans (Nat.le_of_eq size)
    (Nat.le_trans (h.affordable _ home ok) (Nat.le_of_not_le short))

theorem tie_raw (home : emb β=corner0)
    (bound : h.kit.plan.limit≤2*(n*n)) (walk : Walk β (h.board β) β w id β)
    (easy : w.length=h.price (Guard.extend true (fun _ => false)))
    (avoid : sideStep false∉(β::w).map emb) :
    Tie.Raw β (h.board β) w (∃ x, eval l x=true) := by
  have sat := Guard.easy l (fun _ => false)
  have opt := h.free_best l home walk sat easy
  have st := h.placed.static home
  have upper := Nat.le_trans (Nat.le_of_eq easy) (Nat.le_trans (h.affordable _ home sat) bound)
  have low : 2≤w.length := by
    have tip := h.kit.plan.tip_lo false
    have base := h.kit.plan.large
    rw [easy,h.equal_price,Grid.rawCost]
    omega
  refine ⟨home,opt,⟨low,upper⟩,rotated_distance st h.kit.raw.cover,avoid,?_,?_⟩
  · intro u best
    obtain ⟨x,ok,_,_,_,away⟩ := (h.best _ home ⟨_,sat⟩ best.1).mp best
    refine ⟨x none,away,?_⟩
    intro eq
    rw [Guard.evaluates,eq] at ok
    exact ⟨_,ok⟩
  rintro ⟨x,ok⟩
  have yes : eval (Guard.layers l) (Guard.extend false x)=true := (Guard.evaluates l _).trans ok
  obtain ⟨u,good,size,ends⟩ := h.encode _ home yes
  have best := h.free_best l home good yes size
  obtain ⟨y,_,_,_,_,away⟩ := (h.best _ home ⟨_,sat⟩ good).mp best
  cases e : y none with
  | false => exact ⟨u,best,by rw [e] at away; exact away⟩
  | true =>
    obtain ⟨r,t,_,loc,eq,_⟩ := ends
    rw [e] at away
    change sideStep false ∉ _ at away
    change emb r = sideStep false at loc
    exact False.elim (away (by rw [eq]; simp [loc]))

#print axioms free_best
#print axioms tie_raw
end TileNet.Frame.Printed

