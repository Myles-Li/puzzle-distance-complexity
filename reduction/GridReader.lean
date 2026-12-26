-- SPDX-License-Identifier: MIT
import GridSpoke
import GridWriter
/-!
从有限方盘上的合法路径反解所有输入位。恢复树和交口分组只出现在证明中，
执行程序直接检验管外分量对，既不调用选择公理，也不搜索可行赋值。
-/
namespace Grid.Braid
open TileCharge Physical SwitchCost PuzzleLogic Upper.Forge TileNet.Frame AIG DirectedTRVB
variable {m n : Nat} {I G B : Type} [DecidableEq I] [DecidableEq G] [DecidableEq B]
    {d : Circuit I G} {is : Enum I} {gs : Enum G} {u : I}
    {f : ArcNet.Network B} {φ : Vertex I G → B}

def observe (p : AIG.Frame.Program d is gs u f φ) (tube : Pipe) (vis : List Cell) :=
  Scan.recover (AIG.Frame.data p) (AIG.Frame.slots φ u) tube vis

theorem observe_eq (p : AIG.Frame.Program d is gs u f φ)
    {β : Pos n} {A : Board n} {r : RootPlan} {s vis : List Cell}
    {a : Zone} {zs os ss : Zones} {i : Bool} {vs : List Nat}
    (st : RootStatic r β A) (foot : Footprint r vis s)
    (g : Groups r s a zs os [] ss) (rc : Recovery r a os i vs)
    (sg : r.g=(AIG.Frame.packed p).net) (sr : r.rest=(AIG.Frame.packed p).rest)
    {x : I → Bool} (lab : (AIG.Frame.packed p).Labels vs x) :
    observe p r.tube vis=x := by
  have away (j : I) : (AIG.Frame.slots φ u j).1≠none :=
    Bosboom.off_root p (by simp [AIG.raw,AIG.Frame.anchor,FormulaCompile.lit])
  exact Scan.recover_eq (AIG.Frame.data p) (TileNet.Frame.Diagram p)
    (AIG.Frame.slots φ u) away st foot g rc sg sr lab

variable (b : AIG.Frame.Blueprint d is gs u) (pick : Fin m → I)
    (one : _root_.Marked.Injective pick)

def parse (z : Bits m) (qs : List (Pos (Site.width b m))) : I → Bool :=
  letI := b.q.eq
  let k := ((install b pick one).root z)
  observe b.q.plan k.tube ((Site.home b m::qs).map emb)

theorem parse_ok (l : Layers d) (z : Bits m) (qs : List (Pos (Site.width b m)))
    (ok : Walk (Site.home b m) ((install b pick one).input (Site.home b m) z)
      (Site.home b m) qs id (Site.home b m))
    (short : qs.length ≤ (install b pick one).K + 2*m) :
    let x := parse b pick one z qs
    AIG.eval l x=true ∧
      (install b pick one).K + 2*distance z (fun j => x (pick j)) ≤ qs.length := by
  letI := b.q.eq
  let a := install b pick one
  have st := a.static (Site.at_corner b m) z
  have bound := Nat.le_trans short (a.budget (Nat.le_refl _) z)
  obtain ⟨s,first,zs,os,ss,i,vs,foot,g,rc⟩ := ok.recovery st bound
  obtain ⟨h,r,acc⟩ := g.allocate st
  obtain ⟨low,_⟩ := ok.root_estimate st foot g rc acc
  obtain ⟨good,_,lab,_⟩ := AIG.Frame.backward l b.q.plan (i:=i) (a.tree_back z rc.tree)
  have eq : parse b pick one z qs = (AIG.Frame.packed b.q.plan).decode vs :=
    observe_eq b.q.plan st foot g rc rfl rfl lab
  have price := a.exact_price rfl z i (read_input b.q.plan pick one lab)
  simp only [eq]
  exact ⟨good,Nat.le_trans (Nat.le_of_eq price.symm) low⟩

#print axioms parse_ok

def answer (z : Bits m) (qs : List (Pos (emit b pick one).side)) : Bits m × (I → Bool) :=
  let x := parse b pick one z (qs.map turn)
  (fun j => x (pick j),x)

theorem answer_ok (l : Layers d) (z : Bits m) (qs : List (Pos (emit b pick one).side))
    (ok : (physical (emit b pick one).blank).valid ((emit b pick one).board z) qs)
    (short : qs.length ≤ (emit b pick one).base+2*m) :
    let pair := answer b pick one z qs
    AIGModel l pick pair.1 pair.2 ∧ (emit b pick one).base+2*distance z pair.1≤qs.length := by
  simp only [answer]
  let β := Site.home b m
  have restored := turn_restore (β:=β) (A:=(install b pick one).input β z) (qs:=qs) ok
  have le : (qs.map turn).length ≤ (install b pick one).K + 2*m := by
    rw [List.length_map]
    exact short
  obtain ⟨sat,cost⟩ := parse_ok b pick one l z (qs.map turn) restored le
  rw [List.length_map] at cost
  exact ⟨⟨sat,fun _ => rfl⟩,cost⟩

def bridge (l : Layers d) : (emit b pick one).Program (AIGModel l pick) where
  encode z _ x := path b pick one l z x
  decode := answer b pick one
  legal z q x sat := by
    obtain ⟨ok,len,_⟩ := path_ok b pick one l z q x sat
    exact ⟨ok,len⟩
  bound z qs ok short := answer_ok b pick one l z qs ok short

#print axioms bridge



end Grid.Braid
