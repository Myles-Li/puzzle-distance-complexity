-- SPDX-License-Identifier: MIT
import FrameAddress
import FrameStart

/-! 每条可选弧沿主框或在交换框内行走。由画面的小段反推逻辑源位和可选槽，
    确保所有可选弧都有独立身份。 -/
namespace Weave
open RibbonLayout Scene Bosboom
variable {X C : Type}

def baseArc : Marked.Arc (Node X C) → FrameArc X C
  | (.main (.var x),false) => .outer x
  | (.main (.var x),true) => .entry x
  | (.main (.seg j i),false) => .botEntry (j,i)
  | (.main (.seg j i),true) => .startAux (j,i)
  | (.aux j i,false) => .crossAux (j,i)
  | (.aux j i,true) => .returnAux (j,i)

def capArc (z : Ribbon.Port C) : Bool → Bool → Bool → FrameArc X C
  | true,false,false => .topBack z
  | true,false,true => .topMid z
  | true,true,false => .topReverse z
  | true,true,true => .topNext z
  | false,false,true => .botBack z
  | false,false,false => .botMid z
  | false,true,true => .botReverse z
  | false,true,false => .botEnd z

def toWing (i : Nat) (k : Lane) (b t r : Bool) : Route X C :=
  if t && (r == b) then ⟨.box i (.turn k (!b) (down k)),true⟩
  else if r=b then ⟨.box i (.side k (!b) 1),!down k⟩
  else ⟨.box i (.side k (!b) (if t == down k then 2 else 0)),down k⟩

def optional (_ : FrameSpec X C) : Plug X C → Route X C
  | (.base v,r) => ⟨.frame (baseArc (v,r)),false⟩
  | (.pivot i k,r) => ⟨.box i (.turn k r (!down k)),false⟩
  | (.cap (.frame z) b t,r) => ⟨.frame (capArc z b t r),false⟩
  | (.cap (.wing i k) b t,r) => toWing i k b t r

def readFrame : FrameArc X C → Option (Plug X C)
  | .outer x => some (.base (.main (.var x)),false)
  | .entry x => some (.base (.main (.var x)),true)
  | .botEntry z => some (.base (.main (.seg z.1 z.2)),false)
  | .startAux z => some (.base (.main (.seg z.1 z.2)),true)
  | .crossAux z => some (.base (.aux z.1 z.2),false)
  | .returnAux z => some (.base (.aux z.1 z.2),true)
  | .topBack z => some (.cap (.frame z) true false,false)
  | .topMid z => some (.cap (.frame z) true false,true)
  | .topReverse z => some (.cap (.frame z) true true,false)
  | .topNext z => some (.cap (.frame z) true true,true)
  | .botBack z => some (.cap (.frame z) false false,true)
  | .botMid z => some (.cap (.frame z) false false,false)
  | .botReverse z => some (.cap (.frame z) false true,true)
  | .botEnd z => some (.cap (.frame z) false true,false)
  | _ => none

def readOptional : Piece X C → Option (Plug X C)
  | .frame e => readFrame e
  | .box i (.turn k r t) =>
    if t=down k then some (.cap (.wing i k) (!r) true,!r)
    else some (.pivot i k,r)
  | .box i (.side k r t) =>
    if t.val=1 then some (.cap (.wing i k) (!r) false,!r)
    else some (.cap (.wing i k) (!r) ((t.val == 2) == down k),r)
  | _ => none

variable (u : FrameSpec X C)

theorem optional_read (e : Plug X C) : readOptional (Weave.optional u e).piece=some e := by
  rcases e with ⟨s,r⟩
  cases s with
  | base v =>
    rcases v with w|⟨j,i⟩
    · cases w <;> cases r <;> rfl
    cases r <;> rfl
  | pivot i k => cases h : down k <;> simp [Weave.optional,h,readOptional]
  | cap z b t =>
    cases z with
    | frame => cases b <;> cases t <;> cases r <;> rfl
    | wing i k =>
      cases h : down k <;> cases b <;> cases t <;> cases r <;>
        simp [Weave.optional,toWing,h,readOptional]

theorem optional_inj {e f : Plug X C} (eq : (Weave.optional u e).piece=(Weave.optional u f).piece) :
    e=f := by
  have v := congrArg readOptional eq
  rwa [optional_read,optional_read,Option.some.injEq] at v

theorem optional_root (r : Bool) :
    Weave.optional u (.base (.main (.var u.root)),r) =
      ⟨.frame (if r then .entry u.root else .outer u.root),false⟩ := by
  cases r <;> rfl

theorem optional_ok {n : Nat} {e : Plug X C} (h : active n e.1) :
    (Weave.optional u e).piece.ok u.columns n ∧ freePiece (Weave.optional u e).piece := by
  rcases e with ⟨s,r⟩
  cases s with
  | base v =>
    rcases v with w|⟨j,i⟩
    · cases w <;> cases r <;> exact ⟨True.intro,True.intro⟩
    cases r <;> exact ⟨True.intro,True.intro⟩
  | pivot => exact ⟨⟨h,True.intro⟩,True.intro⟩
  | cap z b t =>
    cases z with
    | frame => cases b <;> cases t <;> cases r <;> exact ⟨True.intro,True.intro⟩
    | wing =>
      cases b <;> cases t <;> cases r <;> exact ⟨⟨h,True.intro⟩,True.intro⟩


variable [DecidableEq X] [DecidableEq C]
variable {u : FrameSpec X C} {a : FrameDrawing X C} {cs : List Nat}

/-- 逐条对齐逻辑源、目的与物理折线首末。 -/
def Aligned (a : FrameDrawing X C) (cs : List Nat) (u : FrameSpec X C) (e : Plug X C) :=
  let r := (Weave.optional u e).path a cs
  r.start=Scene.loc a cs (place true e.1) ∧
  r.finish=Scene.loc a cs (place false ((Frame.specKey u).send e).1)

theorem basePath (h : a.Valid u cs.length) (v : Node X C) (r : Bool) :
    Aligned a cs u (.base v,r) := by
  rcases v with w|⟨j,i⟩
  · cases w <;> cases r <;>
      simp [Aligned,Weave.optional,Route.path,baseArc,Scene.line,h.head,h.tail,
        FrameDrawing.startAt,FrameSpec.head,FrameSpec.tail,Scene.loc,place,Frame.specKey,
        Spec.send,lead,mainIn,mainOut] <;> rfl
  cases r <;>
    simp [Aligned,Weave.optional,Route.path,baseArc,Scene.line,h.head,h.tail,
      FrameDrawing.startAt,FrameSpec.head,FrameSpec.tail,Scene.loc,place,Frame.specKey,
      Spec.send,lead,mainIn,mainOut]

theorem capPath (h : a.Valid u cs.length) (z : Ribbon.Port C) (b t r : Bool) :
    Aligned a cs u (.cap (.frame z) b t,r) := by
  cases b <;> cases t <;> cases r <;>
    simp [Aligned,Weave.optional,Route.path,capArc,Scene.line,h.head,h.tail,
      FrameDrawing.startAt,FrameSpec.head,FrameSpec.tail,Scene.loc,place,Frame.specKey,
      Spec.send,Spec.endAt,lead,mainIn,mainOut] <;>
    first | rfl | exact ⟨rfl,rfl⟩ | cases u.later z <;> first | rfl | exact ⟨rfl,rfl⟩

theorem coreFirst (c : TileCharge.Cell) (b : Core.Arc) :
    (Core.route c b).start = Core.first c b := (Core.nice c b).start
theorem coreLast (c : TileCharge.Cell) (b : Core.Arc) :
    (Core.route c b).finish = Core.last c b := (Core.nice c b).finish

theorem pivotPath (a : FrameDrawing X C) (cs : List Nat) (u : FrameSpec X C)
    (i : Nat) (k : Lane) (r : Bool) :
    Aligned a cs u (.pivot i k,r) := by
  cases h : down k <;> cases r <;>
    simp [Aligned,Weave.optional,Route.path,Scene.line,coreFirst,coreLast,
      Core.first,Core.last,Scene.loc,place,Spec.send,lead,h] <;> first | rfl | exact ⟨rfl,rfl⟩

set_option maxHeartbeats 700000 in
theorem wingPath (a : FrameDrawing X C) (cs : List Nat) (u : FrameSpec X C)
    (i : Nat) (k : Lane) (b t r : Bool) :
    Aligned a cs u (.cap (.wing i k) b t,r) := by
  cases h : down k <;> cases b <;> cases t <;> cases r <;>
    simp [Aligned,Weave.optional,Route.path,toWing,Scene.line,coreFirst,coreLast,
      Core.first,Core.last,Scene.loc,place,Spec.send,Spec.endAt,h] <;> first | rfl | exact ⟨rfl,rfl⟩

theorem optional_path (h : a.Valid u cs.length) (e : Plug X C) : Aligned a cs u e := by
  rcases e with ⟨s,r⟩
  cases s with
  | base v => exact basePath h v r
  | pivot i k => exact pivotPath a cs u i k r
  | cap tag b t =>
    cases tag with
    | frame z => exact capPath h z b t r
    | wing i k => exact wingPath a cs u i k b t r

#print axioms optional_inj
#print axioms optional_root
#print axioms optional_ok
#print axioms optional_path


theorem optional_start (h : a.Valid u cs.length) (e : Plug X C) :
    ((Weave.optional u e).path a cs).start=Scene.loc a cs (place true e.1) :=
  (optional_path h e).1

theorem optional_finish (h : a.Valid u cs.length) (e : Plug X C) :
    ((Weave.optional u e).path a cs).finish=
      Scene.loc a cs (place false ((Frame.specKey u).send e).1) :=
  (optional_path h e).2

theorem optional_valid {e : Plug X C} (h : a.Valid u cs.length) (act : active cs.length e.1) :
    let r := Weave.optional u e
    r.piece.ok u.columns cs.length ∧ freePiece r.piece ∧
      (r.path a cs).start=Scene.loc a cs (place true e.1) ∧
      (r.path a cs).finish=Scene.loc a cs (place false ((Frame.specKey u).send e).1) :=
  ⟨(optional_ok u act).1,(optional_ok u act).2,optional_path h e⟩

#print axioms optional_valid

end Weave
