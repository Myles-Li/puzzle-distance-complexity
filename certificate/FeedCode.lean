-- SPDX-License-Identifier: MIT
-- 已知四臂口接入序列时，逐次找唯一已到达的腿，插入相应十字连接。
import DualPlan
import LatticeCode

namespace Upper.Network
open TileCharge Units Pipe

def parent (t : Physical.Ports) (u : Junction.Tubes) : Side :=
  if t.w ∉ u then .west else if t.e ∉ u then .east else
  if t.n ∉ u then .north else .south

theorem parent_old {t : Physical.Ports} {u : Junction.Tubes}
    (existsOld : ∃ j, j ∈ t.ids ∧ j ∉ u) : num t (parent t u) ∉ u := by
  unfold parent
  split
  · assumption
  next w =>
    split
    · assumption
    next e =>
      split
      · assumption
      next n =>
        obtain ⟨j,mem,off⟩ := existsOld
        simp [Physical.Ports.ids] at mem
        simp [num]
        rcases mem with rfl | rfl | rfl | rfl <;> first | assumption | contradiction

def place (g : Junction.Net) (chart : Nat → Router) (D : Nat) :
    Junction.Tubes → List Nat → Net
  | _,[] => []
  | u,v::vs =>
    let t := chart v
    t.chain D (parent t.port u) ++ place g chart D (Junction.unvisited u (g.legs v)) vs

variable {g : Junction.Net} {u : Junction.Tubes} {vs : List Nat} {v n : Nat}
  {D : Nat} {chart : Nat → Router} {bank : Nat → Net} {base : Net}

theorem place_ok (du : Junction.distinct u) (tree : Junction.Tree g u vs)
    (ports : PortMap g chart D bank u vs) (depth : 0 < D) :
    Wires chart D vs (place g chart D u vs) ∧ Live bank u (place g chart D u vs) := by
  induction tree with
  | done => exact ⟨.nil,fun P _ _ lit => ⟨all_nil _,fun j => lit j (by simp)⟩⟩
  | @grow v u vs _ old _ _ ih =>
    obtain ⟨y,hy,early⟩ := old
    obtain ⟨ins,which,_⟩ := ports v (by simp)
    let d := parent (chart v).port u
    have before : num (chart v).port d ∉ u := parent_old ⟨y,(which _).mp hy,early⟩
    obtain ⟨dis,cov,_⟩ := Junction.removal (l := g.legs v) du
    have smaller : PortMap g chart D bank (Junction.unvisited u (g.legs v)) vs := by
      intro w mem
      obtain ⟨h,eq,fee⟩ := ports w (List.mem_cons.mpr (.inr mem))
      exact ⟨⟨h.1,h.2.1,fun f hf => h.2.2 _ ((cov _).mp hf).1⟩,eq,fee⟩
    obtain ⟨draw,live⟩ := ih dis smaller
    refine ⟨.step v d draw,?_⟩
    intro P cl all lit
    have h := closed_cat.mp cl
    obtain ⟨wire,new⟩ := Router.spread ins depth h.1 all (lit _ before)
    have left : ∀ j, j ∉ Junction.unvisited u (g.legs v) → All P (bank j) := by
      intro j no
      by_cases already : j ∈ u
      · have arm : j ∈ g.legs v := Classical.byContradiction
          (fun bad => no ((cov j).mpr ⟨already,bad⟩))
        exact new j already ((which _).mp arm)
      exact lit j already
    obtain ⟨finish,done⟩ := live P h.2 (fun j hj => all _ ((cov _).mp hj).1) left
    exact ⟨all_cat.mpr ⟨wire,finish⟩,done⟩

theorem layout {r : Cell}
    (tree : Junction.Tree g u vs) (ok : Setup g chart D bank u vs base n)
    (seed : Seed bank u base r) :
    let s := place g chart D u vs
    Wires chart D vs s ∧ Units.Packed (base ++ s) ∧
      (∀ p, Has (base ++ s) p → On n p) ∧ Reach (base ++ s) r ∧
      total Unit.boxes s = 0 ∧
      total Unit.dots s = (16*D-9)*vs.length + Junction.toll g vs := by
  let s := place g chart D u vs
  obtain ⟨wire,live⟩ := place_ok ok.distinct tree ok.ports ok.depth
  have valid : ∀ v ∈ vs, (chart v).valid := fun v hv => (ok.ports _ hv).1.1
  have zone (p : Cell) (hp : Has s p) : On n p ∧ ¬ Has base p := by
    obtain ⟨v,hv,loc⟩ := wire.inside valid ok.depth hp
    exact ok.usable v hv p loc
  refine ⟨wire,pack_cat.mpr ⟨ok.basePack,wire.packed (no_repeat ok.distinct tree)
    valid ok.depth ok.separate,fun p h k => (zone p k).2 h⟩,?_,?_,wire.totals ok.ports ok.depth⟩
  · intro p h
    exact (has_cat.mp h).elim (ok.baseIn p) (fun k => (zone _ k).1)
  · intro P cl start
    obtain ⟨baseCl,wireCl⟩ := closed_cat.mp cl
    obtain ⟨begin,done⟩ := seed P baseCl start
    obtain ⟨w,b⟩ := live P wireCl (fun j hj x hx => baseCl x (ok.support j hj _ hx)) begin
    exact all_cat.mpr ⟨done b,w⟩

#print axioms place_ok
#print axioms layout
end Upper.Network
