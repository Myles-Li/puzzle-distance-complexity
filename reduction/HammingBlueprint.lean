-- SPDX-License-Identifier: MIT
import HammingPaint

/-! 消去临时的 Gates 和公共基费假设。
    另给任意公式到无平面布线限制的交口树实例的确定性归约。 -/
namespace PuzzleLogic
open SwitchCost TileCharge
open Physical (RootPlan RootStatic Board Pos)
variable {s a n : Nat}

structure Routing (f : Statement s (Fin a)) where
  T : Type
  [deq : DecidableEq T]
  wire : ArcNet.Network T
  φ : AIG.Vertex (Raw s a) (rawLogic f).G → T
  program : AIG.Program (rawLogic f).net (rawEnum s a) (rawLogic f).gates wire φ

attribute [local instance] Routing.deq

namespace Routing
variable {f : Statement s (Fin a)} (u : Routing f)

/-- 不指定平面布局时，输入语法直接给出一个接线程序。 -/
def sequential (f : Statement s (Fin a)) : Routing f :=
  let p := AIG.sequential (rawLogic f).net (rawEnum s a) (rawLogic f).gates
  { T:=p.T, deq:=p.eq, wire:=p.net, φ:=p.mark, program:=p.plan }

def pin := pinName u.program none (rawPin a)
def graph := AIG.network u.program none (fun _ => 0)
def inactive (i : Bool) := DirectedTRVB.remaining (AIG.idsOf u.program none) i

theorem trees (q : Bits s) (i : Bool) :
    (∃ y, Holds f q y) ↔
    ∃ vs, Junction.Tree u.graph (u.inactive i) vs ∧ Chosen u.pin vs q := by
  constructor
  · rintro ⟨y,good⟩
    have h := AIG.witness_ok (rawLogic f).schedule u.program none (fun _ => 0)
      (raw_make f q y good i)
    exact ⟨_,h.1.1,fun j c => h.2.2 (rawPin a j) c⟩
  rintro ⟨vs,t,x⟩
  obtain ⟨yes,_,tags,_⟩ := AIG.recover (rawLogic f).schedule u.program none t
  let b := AIG.decodeTree u.program none vs
  have eq : rawQuery b=q := by
    funext j
    exact (x j _).mp ((tags (rawPin a j) _).mpr rfl)
  have e : Holds f (rawQuery b) (rawProof b) := (raw_eval f _).mp yes
  exact ⟨_,by rw [←eq]; exact e⟩

theorem different : ∀ i j b c, u.pin i b=u.pin j c → i=j ∧ b=c := by
  intro i j b c eq
  have h := AIG.labels_ok u.program none (rawPin a) (raw_distinct a) (fun _ => by
    simp [rawPin])
  have same : (i,b)=(j,c) := h.1 eq
  exact ⟨congrArg Prod.fst same,congrArg Prod.snd same⟩

theorem total_bound :
    AIG.totalVertices u.program ≤
      52+8*(s+a+1)+392*f.size+4*(u.program.ties+u.program.columns) := by
  rw [AIG.totalVertices,raw_size]
  have := (raw_cost f).1
  omega

end Routing

variable {f : Statement s (Fin a)} {r : Bits s → RootPlan}

theorem abstractTrees (f : Statement s (Fin a)) (q : Bits s) (i : Bool) :
    let u := Routing.sequential f
    (∃ y, Holds f q y) ↔
    ∃ vs, Junction.Tree u.graph (u.inactive i) vs ∧ Chosen u.pin vs q :=
  (Routing.sequential f).trees q i

/-- 材料按固定次序列出根头、其他普通方块和激活桥块。
    编号条件是明确的被选交口及开关方向，没有对 d 输入路径或距离。 -/
structure Blueprint (f : Statement s (Fin a)) where
  placed : Routing f
  side : Nat
  blank : Pos side
  input : Bits s → Board side
  root : Bits s → RootPlan
  paint : Paint root
  index : ∀ z, Physical.Logic.Index (root z) placed.program none
  fixed : ∀ z, RootStatic (root z) blank (input z)
  cover : ∀ z x, (root z).tube x ≠ none → ∃ m ∈ (root z).marks, x ∈ m.labels
  costFree : ∀ z, (root z).bias=0
  width : ∀ z, (root z).M=s
  off : ∀ z m, m∈paint.plain → (root z).sw.active m=false
  on : ∀ z i, (root z).sw.active (orient (paint.live i) (z i))=true
  tags : ∀ z i, (root z).sw.want (orient (paint.live i) (z i))=placed.pin i (z i)
  housing : ∀ z x, AIG.eval (rawLogic f).schedule x=true → ∃ a : Upper.Network.Dual,
    a.Static (root z) (x none)
      (AIG.witness (rawLogic f).schedule placed.program none (root z).g.weight x) side

namespace Blueprint
variable (d : Blueprint f)

/-- 共同基费由静态尺寸算出，不为每条命令串另行指定。 -/
def K := 6*(4+d.paint.plain.length+s)+
  2*((16*(160*(s+1))-9)*DirectedTRVB.count (AIG.idsOf d.placed.program none)
    +1000*(s+1)+1900*(s+1))

theorem cost (z : Bits s) : startCost (d.root z)=d.K := by
  unfold K startCost RootPlan.base RootPlan.fixed RootPlan.depth RootPlan.rate RootPlan.D
    RootPlan.scale
  rw [d.paint.equalSize z,d.width,(d.index z).hubs]

theorem verify : Sheets (rawLogic f).schedule d.placed.program none (rawPin a)
    d.blank d.input d.root d.K where
  index := d.index
  fixed := d.fixed
  cover := d.cover
  bias := d.costFree
  room z := Nat.le_of_eq (d.width z).symm
  cost := d.cost
  layout z := ⟨d.paint.plain,_,d.paint.bodies z,d.off z,d.on z,d.tags z⟩
  sites := d.housing

def diagram : Diagram f where
  T := d.placed.T
  deq := d.placed.deq
  wire := d.placed.wire
  φ := d.placed.φ
  program := d.placed.program
  side := d.side
  blank := d.blank
  input := d.input
  root := d.root
  base := d.K
  sheets := d.verify
  gates := d.paint.gates d.fixed d.cover

theorem embed :
    Embed (physical (turn d.blank)) (Holds f) d.K (fun z => transform (d.input z)) :=
  d.diagram.valid

theorem exact (h : Feasible (Holds f)) (z : Bits s) (j : Nat) :
    Exact (ordinary (turn d.blank)) (transform (d.input z)) (d.K+2*j) ↔
      Nearest (Holds f) z j :=
  (d.embed.ordinary h).exact h z j

end Blueprint

#print axioms Routing.trees
#print axioms Routing.different
#print axioms Routing.total_bound
#print axioms abstractTrees
#print axioms Blueprint.cost
#print axioms Blueprint.verify
#print axioms Blueprint.diagram
#print axioms Blueprint.exact
end PuzzleLogic
