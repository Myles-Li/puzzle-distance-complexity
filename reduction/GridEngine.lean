-- SPDX-License-Identifier: MIT
import GridReader
/-!
实际方盘的双向算法。输入关系可以永不成立，此时只有低成本路径不存在，
生成的所有盘仍可还原。所有构造都使用负文字首根，不需要额外的保护副本。
-/
namespace Grid
open Physical PuzzleLogic SwitchCost
variable {m r : Nat}

def engine (f : Statement m (Fin r)) : (compile f).Program (Holds f) :=
  (Braid.bridge (draw f) (rawPin r) (raw_distinct r) (rawLogic f).schedule).change (rawChange f)

def directionEngine (f : Form (PuzzleLogic.Raw m r)) : (direct f).Program (Directed f) :=
  (Braid.bridge (route f) (rawPin r) (raw_distinct r) (control f).schedule).change (directChange f)

/-- 与原先的受保护编译器接口完全兼容。 -/
def builder : PuzzleLogic.Builder where
  run := compile
  certified f _ := engine f

def Complete.machine {Y : Type} {p : Panel m} {R : Bits m → Y → Prop}
    (h : Complete p) (a : p.Program R) : Engine p.rule R p.base p.board where
  encode := a.encode
  decode := a.decode
  legal z q x yes := ⟨⟨p.blank,(a.legal z q x yes).1⟩,(a.legal z q x yes).2⟩
  bound z w ok cheap := a.bound z w ((move_iff (closedHole (h.reaches z)) w).mp ok) cheap

def transfer (f : Statement m (Fin r)) :=
  (compile_ok f).2.1.machine (engine f)

def decode (f : Statement m (Fin r)) (z : Bits m) (w : List (Pos (compile f).side)) :=
  (transfer f).decode z w

theorem encode_eq (f : Statement m (Fin r)) (z q : Bits m) (x : Bits r) :
    (transfer f).encode z q x=write f z q x := by
  simp only [transfer,Complete.machine,engine,Engine.change,rawChange,Braid.bridge,write]

theorem decoded (f : Statement m (Fin r)) (z : Bits m) (w : List (Pos (compile f).side))
    (ok : (compile f).rule.valid ((compile f).board z) w)
    (cheap : w.length≤(compile f).base+2*m) :
    let pair := decode f z w
    Holds f pair.1 pair.2 ∧ (compile f).base+2*distance z pair.1≤w.length :=
  (transfer f).bound z w ok cheap

theorem minimum (f : Statement m (Fin r)) (valid : Feasible (Holds f))
    (z : Bits m) (w : List (Pos (compile f).side))
    (ok : Optimal (compile f).rule ((compile f).board z) w) :
    let pair := decode f z w
    Holds f pair.1 pair.2 ∧ w.length=(compile f).base+2*distance z pair.1 ∧
    ∀ q y, Holds f q y → distance z pair.1≤distance z q :=
  (transfer f).decodeOptimal valid (z:=z) (w:=w) ok

theorem compile_nearest (f : Statement m (Fin r)) (valid : Feasible (Holds f))
    (z : Bits m) (t : Nat) :
    let p := compile f
    Exact p.rule (p.board z) (p.base+2*t) ↔ Nearest (Holds f) z t :=
  (transfer f).embed.exact valid z t

#print axioms engine
#print axioms builder
#print axioms transfer
#print axioms decoded
#print axioms minimum
#print axioms compile_nearest

end Grid
