-- SPDX-License-Identifier: MIT
-- 物理最短路与真实并行答案。根为真一侧总能实现最小罚值，根为假一侧恰在输出公式接受时也能实现。
import TileHonest
namespace TileNet.Answers
open SwitchCost AIG DirectedTRVB Physical TileCharge PuzzleLogic TileNet.Frame
variable {m a : Nat} (q : Fin m → Form (Fin a)) (g : Form (Fin m))
    {G B : Type} [DecidableEq G] [DecidableEq B]
    {d : Circuit (Input m a) G} {is : Enum (Input m a)} {gs : Enum G}
    {f : ArcNet.Network B} {φ : Vertex (Input m a) G → B}
    {p : AIG.Frame.Program d is gs none f φ}
    {n : Nat} {b : Tiles.Map} {β : Pos n}
    (h : Printed p (select a) (separate m a) 0 (ones m) b n)
    (l : Layers d) (sem : ∀ x, eval l x=true ↔ Accept q g x) (y : Bits m)

def baseline := Grid.rawCost h.kit false 0 + 2*penalty y

theorem charge (x : Input m a → Bool) : h.price x=baseline h (replies x) := by
  rw [h.cost_parts]
  simp only [ite_self,Nat.zero_add]
  rfl

theorem minimum (sem : ∀ x, eval l x=true ↔ Accept q g x) (hon : Honest q y) (home : emb β=corner0)
    {x : Input m a → Bool} (ok : Accept q g x) (same : replies x=y) :
    ∃ u, ShortestClosed β (h.board β) u ∧ u.length=baseline h y ∧
      sideStep (!(x none))∉(β::u).map emb := by
  have sat := (sem _).mpr ok
  obtain ⟨u,good,len,ends⟩ := h.encode l home sat
  have size := len.trans ((charge h _).trans (congrArg (baseline h) same))
  have opt : ShortestClosed β (h.board β) u := by
    refine ⟨good,?_⟩
    intro t act
    by_cases low : t.length≤h.kit.plan.limit
    · obtain ⟨z,a,le,_⟩ := h.decode l home act low
      have dom := (cheapest hon ((sem _).mp a)).1
      rw [charge] at le
      rw [size]
      unfold baseline at le ⊢
      omega
    exact Nat.le_trans (Nat.le_of_eq len) (Nat.le_trans (h.affordable l home sat)
      (Nat.le_of_not_le low))
  obtain ⟨z,_,_,_,other,away⟩ := (h.best l home ⟨_,sat⟩ good).mp opt
  obtain ⟨r,s,_,side,start,_⟩ := ends
  obtain ⟨v,t,_,edge,begin',_⟩ := other
  have eq := (List.cons.inj (start.symm.trans begin')).1
  subst v
  have same : x none=z none := by
    have t := side.symm.trans edge
    cases e : x none <;> cases e' : z none <;> simp [e,e',sideStep,coord] at t ⊢
  exact ⟨u,opt,size,by rw [same]; exact away⟩

theorem raw (sem : ∀ x, eval l x=true ↔ Accept q g x)
    (hon : Honest q y) (home : emb β=corner0) (bound : h.kit.plan.limit≤2*(n*n)) :
    ∃ w, Tie.Raw β (h.board β) w (sat g y) := by
  obtain ⟨x,ok,yes,honest⟩ := complete q g hon (b:=true) (.inl rfl)
  obtain ⟨w,best,len,away⟩ := minimum q g h l y sem hon home ok honest
  rw [yes] at away
  have st := h.placed.static home
  have low : 2≤w.length := by
    have tip := h.kit.plan.tip_lo false
    have base := h.kit.plan.large
    rw [len,baseline,Grid.rawCost]
    omega
  have high := h.affordable l home ((sem _).mpr ok)
  rw [charge,honest] at high
  refine ⟨w,home,best,⟨low,by omega⟩,rotated_distance st h.kit.raw.cover,away,?_,?_⟩
  · intro u optimal
    have same := Nat.le_antisymm (best.2 _ optimal.1) (optimal.2 _ best.1)
    have cap : u.length≤h.kit.plan.limit := by omega
    obtain ⟨t,ok',le,side⟩ := h.decode l home optimal.1 cap
    have a := (sem _).mp ok'
    have lim := le
    rw [charge] at lim
    have min := cheapest hon a
    unfold baseline at len lim
    have bits := min.2 (by omega)
    have eq : h.price t=u.length := by rw [charge,bits,baseline]; omega
    refine ⟨t none,side eq,?_⟩
    intro out
    rw [←bits]
    exact a.1.resolve_left (by rw [out]; decide)
  intro win
  obtain ⟨z,accepted,zero,truthful⟩ := complete q g hon (b:=false) (.inr win)
  obtain ⟨v,sol,_,side⟩ := minimum q g h l y sem hon home accepted truthful
  rw [zero] at side
  exact ⟨v,sol,side⟩

#print axioms minimum
#print axioms raw
end TileNet.Answers


