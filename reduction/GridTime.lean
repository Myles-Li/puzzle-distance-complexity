-- SPDX-License-Identifier: MIT
import GridFloodMeter
import GridEngine
/-!
读回真实方盘的逐表封顶。输入为设计时保留的带号块表、要读的管号对、初始空位、
以及滑步列表。输出是按输入位原顺序排列的布尔表。建造整幅图纸另计。
-/
namespace Grid.Decoding
open TileCharge Physical Upper.Effort SwitchCost PuzzleLogic Upper.Forge TileNet.Frame
variable {n m r : Nat}

abbrev Requests := List (Nat × Nat)

def batch (table : Book) (vis : List Cell) : Requests → Meter (List Bool)
  | [] => ⟨[],1⟩
  | (u,v)::ps =>
    let b := linked table vis u v
    let t := batch table vis ps
    ⟨b.out::t.out, b.cost + t.cost + 5⟩

theorem batch_ok (table : Book) (vis : List Cell) (ps : Requests)
    {L B : Nat} (cap : vis.length≤L) (book : table.length≤B) :
    (batch table vis ps).out=ps.map (fun p => Scan.paired (read table) vis p.1 p.2) ∧
    (batch table vis ps).cost≤ps.length*(linkRate L B+5)+1 := by
  induction ps with
  | nil => simp [batch]
  | cons p ps ih =>
    obtain ⟨u,v⟩ := p
    obtain ⟨eq,cost⟩ := linked_ok u v cap book
    rw [List.length_cons,Nat.succ_mul]
    exact ⟨by simp only [batch,eq,List.map_cons,ih.1],by simp only [batch]; omega⟩

def inspect (table : Book) (ps : Requests) (β : Pos n) (qs : List (Pos n)) :
    Meter (List Bool) :=
  let b := batch table ((β::qs.map turn).map emb) ps
  ⟨b.out,b.cost+10*qs.length+8⟩

def rate (d j : Nat) := j*(linkRate (2*(d*d)+1) (d*d)+5)+1+10*(2*(d*d))+8

theorem inspect_ok (table : Book) (ps : Requests) (β : Pos n) (qs : List (Pos n))
    {d : Nat} (cap : qs.length≤2*(d*d)) (book : table.length≤d*d) :
    (inspect table ps β qs).out=ps.map (fun p =>
      Scan.paired (read table) ((β::qs.map turn).map emb) p.1 p.2) ∧
    (inspect table ps β qs).cost≤rate d ps.length := by
  have small : ((β::qs.map turn).map emb).length≤2*(d*d)+1 := by
    rw [List.length_map,List.length_cons,List.length_map]; omega
  obtain ⟨eq,le⟩ := batch_ok table _ ps small book
  exact ⟨eq,Nat.add_le_add_right (Nat.add_le_add le (Nat.mul_le_mul_left 10 cap)) 8⟩

open DirectedTRVB AIG
variable {I G : Type} [DecidableEq I] [DecidableEq G]
    {d : Circuit I G} {is : Enum I} {gs : Enum G} {u : I}
    (b : AIG.Frame.Blueprint d is gs u) (pick : Fin m → I) (one : _root_.Marked.Injective pick)

def portPair {B : Type} [DecidableEq B] {f : ArcNet.Network B} {φ : Vertex I G → B}
    (p : AIG.Frame.Program d is gs u f φ) (i : I) :=
  let e := AIG.Frame.data p
  let slots := AIG.Frame.slots φ u
  (tagPipe e slots i,Scan.spokeID e slots i)

def identifiers (js : List I) : Requests :=
  letI := b.q.eq
  js.map (portPair b.q.plan)

def audit (js : List I) (z : Bits m) (qs : List (Pos (Braid.emit b pick one).side)) :=
  inspect (ledger ((Braid.install b pick one).kit z))
    (identifiers b js) (Site.home b m) qs

theorem audit_ok (js : List I) (z : Bits m)
    (qs : List (Pos (Braid.emit b pick one).side)) (width : Site.width b m≤n)
    (short : qs.length≤(Braid.emit b pick one).base+2*m) :
    (audit b pick one js z qs).out=js.map (Braid.parse b pick one z (qs.map turn)) ∧
    (audit b pick one js z qs).cost≤rate n js.length := by
  let a := Braid.install b pick one
  have blocks := ledger_size (a.ready z) (Site.at_corner b m)
  have small := Nat.mul_le_mul width width
  have cap : qs.length≤2*(n*n) := Nat.le_trans short
    (Nat.le_trans (a.simple_budget (Site.at_corner b m) (Nat.le_refl _))
      (Nat.mul_le_mul_left 2 small))
  have book : (ledger (a.kit z)).length≤n*n := by omega
  obtain ⟨eq,price⟩ := inspect_ok _ (identifiers b js) (Site.home b m) qs cap book
  rw [read_ledger (a.ready z),identifiers,List.map_map] at eq
  rw [identifiers,List.length_map] at price
  refine ⟨?_,price⟩
  simp only [audit,Braid.parse,Braid.observe,Scan.recover,Function.comp_def,portPair,
    Family.root,sorted] at eq ⊢
  exact eq




def ports (m r : Nat) : List (PuzzleLogic.Raw m r) :=
  ((indices m).map (rawPin r)) ++ (indices r).map (fun j => some (.inr j))

theorem ports_size (m r : Nat) : (ports m r).length=m+r := by simp [ports]

def timed (f : Statement m (Fin r)) (z : Bits m) (w : List (Pos (compile f).side)) :=
  audit (draw f) (rawPin r) (raw_distinct r) (ports m r) z w

def flatten (p : Bits m × Bits r) :=
  (indices m).map p.1 ++ (indices r).map p.2

/-- 输出与实盘解码器返回的两段比特串一致。表和管号对来自原图纸。 -/
theorem timed_ok (f : Statement m (Fin r)) (z : Bits m) (w : List (Pos (compile f).side))
    (short : w.length≤(compile f).base+2*m) :
    (timed f z w).out=flatten (decode f z w) ∧
    (timed f z w).cost≤rate (degreeFive m r f.size) (m+r) := by
  have width : Site.width (draw f) m≤degreeFive m r f.size := (compile_ok f).1
  obtain ⟨eq,cost⟩ := audit_ok (draw f) (rawPin r) (raw_distinct r) (ports m r) z w width short
  rw [ports_size] at cost
  refine ⟨?_,cost⟩
  rw [ports,List.map_append,List.map_map,List.map_map] at eq
  simp only [timed,flatten,decode,transfer,Complete.machine,engine,Engine.change,
    rawChange,Braid.bridge,Braid.answer,rawProof,Function.comp_def] at eq ⊢
  unfold ports rawProof
  exact eq

theorem extract_timed (f : Statement m (Fin r)) (z : Bits m) (w : List (Pos (compile f).side))
    (ok : (compile f).rule.valid ((compile f).board z) w)
    (short : w.length≤(compile f).base+2*m) :
    let ans := timed f z w
    ans.cost≤rate (degreeFive m r f.size) (m+r) ∧
      ∃ q y, ans.out=flatten (q,y) ∧ Holds f q y ∧
        (compile f).base+2*distance z q≤w.length := by
  obtain ⟨eq,cost⟩ := timed_ok f z w short
  have pack (p : Bits m × Bits r) (a : (timed f z w).out=flatten p)
      (h : Holds f p.1 p.2 ∧ (compile f).base+2*distance z p.1≤w.length) :
      ∃ q y, (timed f z w).out=flatten (q,y) ∧ Holds f q y ∧
        (compile f).base+2*distance z q≤w.length := by
    obtain ⟨q,y⟩ := p
    exact ⟨q,y,a,h⟩
  exact ⟨cost,pack (decode f z w) eq (decoded f z w ok short)⟩

#print axioms timed_ok
#print axioms extract_timed




end Grid.Decoding
