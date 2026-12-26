-- SPDX-License-Identifier: MIT
import MDBGraph
import MDVSignal
import MDTableArray
/-!
仅凭边长、调用门总数、空格方向串线性恢复全部模式位。
处理每一步时至多更新一个布尔数组槽。无需重建标签、线路或逐门调用。
-/
namespace MDBudget.Probe
open MDVisit MDJoin MDCalls MDGrid Belt.Reversed
set_option maxHeartbeats 2400000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 2000

def point (i : Nat) : Cell × Cell := ((mid i+1,9),(mid i,9))
def column (e : Cell × Cell) : Nat := e.2.1.toNat / 136 - 1

theorem index_point (i : Nat) : column (point i)=i := by
  have h : mid i=((136*(i+1) : Nat) : Int) := by unfold mid; omega
  simp only [column,point,h,Int.toNat_ofNat]
  omega

def tag (x : Array Bool) (e : Cell × Cell) :=
  let k := column e
  if k<x.size ∧ e=point k then x.setD k true else x

theorem tag_size (x : Array Bool) (e : Cell × Cell) : (tag x e).size=x.size := by
  unfold tag
  dsimp only
  split
  · exact MDGrid.Tables.write_len _ _ _
  rfl

theorem tag_read (x : Array Bool) (e : Cell × Cell) (i : Nat) (a : i<x.size) :
    (tag x e).getD i false=true ↔ point i=e ∨ x.getD i false=true := by
  unfold tag
  dsimp only
  split
  · rename_i q
    rw [MDGrid.Tables.write_read _ _ _ _ _ q.1]
    split
    · rename_i eq
      exact iff_of_true rfl (.inl (by rw [←eq]; exact q.2.symm))
    rename_i ne
    have n : point i≠e := by intro h; apply ne; rw [←h,index_point]
    simp only [n,false_or]
  rename_i q
  have n : point i≠e := by intro h; apply q; rw [←h,index_point]; exact ⟨a,rfl⟩
  simp only [n,false_or]

def scan (n : Nat) (p : Cell) (x : Array Bool) : List Arrow.Dir → Bill (Array Bool)
  | [] => ⟨x,1⟩
  | d::ds =>
    let q := Arrow.next p d
    let r := scan n q (tag x (turn n p,turn n q)) ds
    ⟨r.val,r.time+2⟩

theorem scan_ok (n : Nat) (p : Cell) (x : Array Bool) (ds : List Arrow.Dir) :
    (scan n p x ds).time=2*ds.length+1 ∧ (scan n p x ds).val.size=x.size ∧
    ∀ i,i<x.size → ((scan n p x ds).val.getD i false=true ↔
      point i∈Arrow.ofList n p ds ∨ x.getD i false=true) := by
  induction ds generalizing p x with
  | nil => simp [scan,Arrow.ofList]
  | cons d ds ih =>
    let q := Arrow.next p d
    let e := (turn n p,turn n q)
    have a := ih q (tag x e)
    rw [scan,List.length_cons,Nat.mul_succ]
    dsimp only
    refine ⟨a.1 ▸ ?_,a.2.1.trans (tag_size x e),?_⟩
    · omega
    intro i b
    have t := a.2.2 i (by rw [tag_size]; exact b)
    rw [tag_read x e i b] at t
    rw [Arrow.ofList,List.mem_cons,or_assoc]
    exact t.trans or_left_comm

def decode (n count : Nat) (ds : List Arrow.Dir) : Bill (Array Bool) :=
  let r := scan n (n,n) (Array.mkArray count false) ds
  ⟨r.val,r.time+count+1⟩

theorem decode_ok (n count : Nat) (ds : List Arrow.Dir) :
    (decode n count ds).time=2*ds.length+count+2 ∧
    (decode n count ds).val.size=count ∧
    ∀ i,i<count → ((decode n count ds).val.getD i false=true ↔
      point i∈Arrow.ofList n (n,n) ds) := by
  have k := scan_ok n ((n:Int),(n:Int)) (Array.mkArray count false) ds
  have size : (Array.mkArray count false).size=count := Array.size_mkArray _ _
  simp only [decode,k.1,k.2.1,size]
  refine ⟨by omega,trivial,?_⟩
  intro i b
  have r := k.2.2 i (by rwa [size])
  simpa only [MDGrid.Tables.blank_read,Bool.false_eq_true,or_false] using r


variable {T C : Type} [DecidableEq T] [DecidableEq C]
    (N : MDFlow.Net T C) {ρ : T → Bool} {xs : List (MDFlow.Port T C)}

def read (n : Nat) (ls : List T) (ds : List Arrow.Dir) (t : T) :=
  (decode n ls.length ds).val.getD (DirectedTRVB.pos t ls) false

theorem point_key (t : T) : point (tapIndex N t)=RouteBook.key (fixtures N) t := by
  simp [point,RouteBook.key,fixtures,mount,Mount.pair,Mount.atCell,signal]

theorem recovered (v : MDFlow.Valid N ρ xs) :
    read (layout N).n N.taps.seq (Output.directions N ρ xs)=ρ := by
  funext t
  have k := decode_ok (layout N).n N.taps.seq.length (Output.directions N ρ xs)
  have h := k.2.2 (tapIndex N t) (tap_lt N t)
  have e := (Arrow.encode (Script.send_ok N v).1).2
  change Arrow.ofList (layout N).n ((layout N).n,(layout N).n)
    (Output.directions N ρ xs)=Script.send N ρ xs at e
  have a := RouteBook.raw_signal (units N) (ready N) (installed N)
    (installed_root N) (v.widen (split N)) t
  rw [e,point_key] at h
  exact Bool.eq_iff_iff.mpr (h.trans a)

theorem all_exact (ds : List Arrow.Dir)
    (path : Arrow.Moves (layout N).n (board (layout N).n (printing N)) ds
      (rowGoal (layout N).n))
    (len : ds.length=amount (printing N)) :
    read (layout N).n N.taps.seq ds =
      Script.parse N (Arrow.ofList (layout N).n ((layout N).n,(layout N).n) ds) := by
  let n := (layout N).n
  let s := Arrow.ofList n (n,n) ds
  have k : Script.ExactWord N s := ⟨Arrow.decode path,(Arrow.of_length _ _ _).trans len⟩
  obtain ⟨ys,v,_,eq⟩ := Script.send_parse N k
  have y := recovered N v
  rw [Output.directions,eq,Arrow.to_of] at y
  exact y

#print axioms recovered
#print axioms all_exact


/-- 在通常行列坐标里，只有从这一格向右的滑步可以置位。 -/
theorem event (n i : Nat) (p : Cell) (d : Arrow.Dir) :
    point i=(turn n p,turn n (Arrow.next p d)) ↔
      p=((n:Int)-9,(n:Int)-137-136*(i:Int)) ∧ d=.right := by
  obtain ⟨x,y⟩ := p
  cases d <;> simp [point,mid,turn,Arrow.next] <;> omega

theorem modes (v : MDFlow.Valid N ρ xs) :
    let ds := Output.directions N ρ xs
    let T := N.taps.seq.length
    let r := decode (layout N).n T ds
    r.time=2*ds.length+T+2 ∧ r.val.size=T ∧
      ∀ t,r.val.getD (tapIndex N t) false=ρ t :=
  ⟨(decode_ok _ _ _).1,(decode_ok _ _ _).2.1,fun t => congrFun (recovered N v) t⟩

#print axioms event
#print axioms modes

end MDBudget.Probe
