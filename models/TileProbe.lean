-- SPDX-License-Identifier: MIT
-- 单探针读假。根为真时有保底解；根为假时，假探针省两步，真探针持平。
import TileSelector
namespace TileNet.Double
open AIG DirectedTRVB PuzzleLogic Physical TileCharge TileNet.Frame
variable {I G B : Type} {d : Circuit I G} (l : Layers d) (r : I)

def pick (r : I) (_ : Fin 1) := r
def seed (_ : Fin 1) := false
theorem one (r : I) : Marked.Injective (pick r) := by
  intro i j _
  exact Fin.ext (by omega)

theorem preset : extendsSat l (pick r) seed ↔ Possible l r false := by
  constructor
  · rintro ⟨x,ok,t⟩
    exact ⟨x,ok,t 0⟩
  rintro ⟨x,ok,t⟩
  exact ⟨x,ok,fun _ => t⟩

variable [DecidableEq I] [DecidableEq G] [DecidableEq B]
    {is : Enum (Option I)} {gs : Enum (Option G)}
    {f : ArcNet.Network B} {φ : Vertex (Option I) (Option G) → B}
    {p : AIG.Frame.Program (Guard.circuit d) is gs none f φ}
    {n : Nat} {a : Tiles.Map}
    (h : Printed p (obs (pick r)) (obs_one (one r)) 1 seed a n)
    {β : Pos n} {w : List (Pos n)}

theorem one_fee (x : I → Bool) (on : x r=true) :
    h.price (Guard.extend false x)=h.kit.plan.reference := by
  have miss : SwitchCost.distance seed (fun j => Guard.extend false x (obs (pick r) j))=1 := by
    simp [SwitchCost.distance,SwitchCost.count,SwitchCost.total,SwitchCost.miss,seed,obs,pick,Guard.extend,on]
  rw [Printed.cost_parts,miss]
  simp [Guard.extend,Grid.rawCost,RootPlan.reference,RootPlan.tip]
  omega

theorem prime (home : emb β=corner0) (walk : Walk β (h.board β) β w id β)
    (fee : w.length=h.kit.plan.reference) (no : ¬Possible l r false) :
    ShortestClosed β (h.board β) w := by
  refine ⟨walk,?_⟩
  intro u ok
  rw [fee]
  exact Nat.le_of_not_lt (fun short => no ((preset l r).mp
    ((saves (one:=one r) h l home).mp ⟨u,ok,short⟩)))

theorem tied (home : emb β=corner0) (walk : Walk β (h.board β) β w id β)
    (fee : w.length=h.kit.plan.reference) (upper : w.length≤2*(n*n))
    (avoid : sideStep false∉(β::w).map emb) (no : ¬Possible l r false) :
    Tie.Raw β (h.board β) w (Possible l r true) := by
  have sat := Guard.easy l (fun _ => false)
  have st := h.placed.static home
  have low : 2≤w.length := by rw [fee,RootPlan.reference]; omega
  refine ⟨home,prime l r h home walk fee no,⟨low,upper⟩,rotated_distance st h.kit.raw.cover,
    avoid,?_,?_⟩
  · intro u best
    obtain ⟨x,ok,_,_,_,away⟩ := (h.best _ home ⟨_,sat⟩ best.1).mp best
    refine ⟨x none,away,?_⟩
    intro eq
    rw [Guard.evaluates,eq] at ok
    have good : eval l (Guard.restrict x)=true := ok
    cases e : Guard.restrict x r with
    | false => exact False.elim (no ⟨_,good,e⟩)
    | true => exact ⟨_,good,e⟩
  rintro ⟨x,ok,on⟩
  have yes : eval (Guard.layers l) (Guard.extend false x)=true := (Guard.evaluates l _).trans ok
  obtain ⟨u,good,size,ends⟩ := h.encode _ home yes
  have best := prime l r h home good (size.trans (one_fee r h x on)) no
  obtain ⟨y,_,_,_,_,away⟩ := (h.best _ home ⟨_,sat⟩ good).mp best
  cases e : y none with
  | false => exact ⟨u,best,by rw [e] at away; exact away⟩
  | true =>
    obtain ⟨v,t,_,loc,eq,_⟩ := ends
    rw [e] at away
    change sideStep false ∉ _ at away
    change emb v = sideStep false at loc
    exact False.elim (away (by rw [eq]; simp [loc]))

#print axioms one_fee
#print axioms tied
end TileNet.Double


