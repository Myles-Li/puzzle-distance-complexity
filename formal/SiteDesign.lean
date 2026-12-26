-- SPDX-License-Identifier: MIT
import TileAnchor
import RibbonSites

/-!
从有向正交三次图生成方片。方片的坐标取自顶点或弧的内点。
每条可选弧的第一个内点放置一座四口交叉，其余内点只做直通或拐弯。
-/
namespace Tiles
open Face (side sweep side_around side_correct)
open Coarse TileCharge Blocks DirectedTRVB Cubic RibbonLayout
structure Job (W : Type) where
  u : Enum W
  d : Digraph W
  a : RibbonLayout.Drawing W
  m : Int
  good : a.Valid d m
  order : a.RootOrder
  long : ∀ e, 2≤(a.edge e).len

namespace Job
variable {W : Type} (j : Job W)

def rigidSide (v : V W) (s : Bool) : Face :=
  if s then side (j.a.loc (v,true)) (j.a.edge (.rigid v)).last
  else side (j.a.beginAt (.rigid v)) (j.a.edge (.rigid v)).first

def arm (v : V W) (s i : Bool) : Face :=
  if s then side (j.a.loc (v,true)) (j.a.edge (.free (v,i))).first
  else side (j.a.loc (v,false)) (j.a.edge (.free (j.d.entering v i))).last

def near (e : Link W) (i : Nat) :=
  let p := j.a.edge e
  side (p.pos i) (p.pos (i-1))
def far (e : Link W) (i : Nat) :=
  let p := j.a.edge e
  side (p.pos i) (p.pos (i+1))

def leadBit (w : W) (s : Bool) : Bool :=
  let v := some w
  decide (¬sweep (j.rigidSide v s) (j.arm v s false) (j.arm v s true))

def node : V W → Bool → Tiles.Chart
  | none,true => Blocks.last
  | none,false => thin (j.arm none false false) (j.arm none false true)
  | some w,s =>
    let i := j.leadBit w s
    tee s (j.rigidSide (some w) s) (j.arm (some w) s i) (j.arm (some w) s (!i))

def relay (e : Link W) (i : Nat) : Tiles.Chart :=
  let f := j.near e i
  let g := j.far e i
  match e with
  | .rigid _ => wide g f
  | .free _ => if i=1 then star g f else thin f g

theorem rootSides : j.rigidSide none true=.w ∧ j.arm none true false=.n ∧
    j.arm none true true=.e ∧ j.rigidSide none false=.e := by
  simp only [rigidSide,arm,↓reduceIte,j.order.west,j.order.north,j.order.right,
    j.good.root,Bool.false_eq_true]
  exact ⟨side_around _ .w,side_around _ .n,side_around _ .e,
    side_around (j.a.beginAt (.rigid none)) .e⟩

theorem different {p x y : Cell} (h : Adj p x) (k : Adj p y) (d : x≠y) :
    side p x ≠ side p y := by
  intro e
  exact d ((side_correct h).symm.trans ((congrArg (fun t : Face => t.around p) e).trans
    (side_correct k)))

theorem arms2 (v : V W) (s : Bool) : j.arm v s false≠j.arm v s true := by
  cases s
  · have ends (b : Bool) : Adj (j.a.loc (v,false)) (j.a.edge (.free (j.d.entering v b))).last := by
      have h := j.good.tail_step (.free (j.d.entering v b))
      simp only [dst,j.d.correct] at h
      exact h
    exact different (ends false) (ends true) (j.good.two_in v)
  · exact different (j.good.head_step (.free (v,false))) (j.good.head_step (.free (v,true))) (j.good.two_out v)

theorem reorder {r f g : Face} (h : r≠f) (t : r≠g) (q : f≠g)
    (e : ¬sweep r f g) : sweep r g f := by
  cases r <;> cases f <;> cases g <;> first | contradiction | (revert e; decide)

theorem arm3 (w : W) (s : Bool) :
    j.rigidSide (some w) s≠j.arm (some w) s false ∧
    j.rigidSide (some w) s≠j.arm (some w) s true := by
  cases s
  · have edges (b : Bool) : Adj (j.a.loc (some w,false))
        (j.a.edge (.free (j.d.entering (some w) b))).last := by
      have h := j.good.tail_step (.free (j.d.entering (some w) b))
      simp only [dst,j.d.correct] at h
      exact h
    have r := j.good.head_step (.rigid (some w))
    have a := j.good.threeB w
    exact ⟨different r (edges false) a.1,different r (edges true) a.2.1⟩
  · have r := j.good.tail_step (.rigid (some w))
    have a := j.good.threeA (some w)
    exact ⟨different r (j.good.head_step (.free (some w,false))) a.1,
      different r (j.good.head_step (.free (some w,true))) a.2.1⟩

theorem triple (w : W) (s : Bool) :
    Triple (j.rigidSide (some w) s) (j.arm (some w) s (j.leadBit w s))
      (j.arm (some w) s (!j.leadBit w s)) := by
  obtain ⟨a,b⟩ := j.arm3 w s
  have h := j.arms2 (some w) s
  by_cases u : sweep (j.rigidSide (some w) s) (j.arm (some w) s false) (j.arm (some w) s true)
  · have q : j.leadBit w s=false := by simp [leadBit,u]
    rw [q]
    exact ⟨a,b,h,u⟩
  · have q : j.leadBit w s=true := by simp [leadBit,u]
    rw [q]
    exact ⟨b,a,Ne.symm h,reorder a b h u⟩

theorem node_ok (v : V W) (s : Bool) : (j.node v s).ok=true := by
  cases v with
  | none =>
    cases s
    · exact thin_ok (j.arms2 none false)
    · exact last_ok
  | some w => exact tee_ok (j.triple w s) s

theorem inner_distinct {e : Link W} {i : Nat} (lo : 0<i) (hi : i<(j.a.edge e).len) :
    j.near e i≠j.far e i := by
  obtain ⟨a,b,c,_⟩ := (j.good.simple e).both lo hi
  exact different a b c

theorem relay_ok {e : Link W} {i : Nat} (lo : 0<i) (hi : i<(j.a.edge e).len) :
    (j.relay e i).ok=true := by
  have n := j.inner_distinct lo hi
  cases e with
  | rigid => exact wide_ok (Ne.symm n)
  | free =>
    unfold relay; dsimp only
    split
    · exact star_ok (Ne.symm n)
    · exact thin_ok n

-- 半边朝四口交叉观察，两根线分别占顺时针 1、2 号口。
def channel : V W → Bool → Bool → Bool → Nat
  | none,false,i,b => if i=b then 0 else 1
  | none,true,i,b => if i then (if b then 3 else 2) else (if b then 1 else 0)
  | some w,s,i,b => if j.leadBit w s=i then (if b then 5 else 6)
    else (if b then 7 else 5)

def rootTint : Nat → Nat
  | 0 => Q false
  | 1 | 2 => P
  | _ => Q true

variable [DecidableEq W]

def rColor : V W → Nat → Nat
  | none,k => rootTint k
  | some w,0 => idPipe j.u (.center w)
  | some w,1 => idPipe j.u (.rail w 0)
  | some w,2 => idPipe j.u (.rail w 1)
  | some w,_ => idPipe j.u (.rail w 2)

def nodeTint : V W → Bool → Nat → Nat
  | none,true,k => rootTint k
  | none,false,0 => idPipe j.u (.direct none false)
  | none,false,_ => idPipe j.u (.twin false)
  | some w,s,4 => idPipe j.u (.tooth w s)
  | some w,s,5 => idPipe j.u (.direct (some w) s)
  | some w,s,6 => idPipe j.u (.spoke w s (j.leadBit w s))
  | some w,s,7 => idPipe j.u (.spoke w s (!j.leadBit w s))
  | some w,_,k => j.rColor (some w) k

def fColor (e : Edge W) (s b : Bool) : Nat :=
  let v := if s then e.1 else j.d.target e
  let i := if s then e.2 else j.d.slot e
  j.nodeTint v s (j.channel v s i b)

def starTint (e : Edge W) : Nat → Nat
  | 0 => j.fColor e false true
  | 1 => j.fColor e false false
  | 2 => j.fColor e true true
  | _ => j.fColor e true false

def relayTint : Link W → Nat → Nat → Nat
  | .rigid v,_ => j.rColor v
  | .free e,1 => j.starTint e
  | .free e,_ => fun i => j.fColor e false (decide (i=1))

def seat : Tube W → Piece
  | .direct v s => (j.a.loc (v,s),if v=none then 0 else 5)
  | .twin s => (j.a.loc (none,s),1)
  | .spoke w s i => (j.a.loc (some w,s),if j.leadBit w s=i then 6 else 7)
  | .center w => (j.a.loc (some w,false),0)
  | .tooth w s => (j.a.loc (some w,s),4)
  | .rail w i => (j.a.loc (some w,false),i.val+1)

def station : Hub W → RibbonLayout.Site W
  | .arc e => .inner (.free e) 1
  | .q w s | .p w s => .vertex (some w,s)

def gate : Hub W → Fork
  | .arc e => dais (j.far (.free e) 1) (j.near (.free e) 1)
  | .q w s => qGate (j.rigidSide (some w) s) s
  | .p w s => pGate (j.rigidSide (some w) s) s

end Job
end Tiles

