-- SPDX-License-Identifier: MIT
import FrameOptional
import RibbonFirmLane

/-! 将每对匹配的 B、A 地址编译成一条实际路径。
    方向由路径编号唯一确定，无需输入逻辑标签或另外猜方向。 -/
namespace Weave
open RibbonLayout Scene Bosboom
variable {X C : Type} {u : FrameSpec X C} {p q : Tip C} {k : Lane}
variable {cs : List Nat} {a : FrameDrawing X C} {s t : Spot X C}

def tap : Spot X C → Tip C
  | .cap z _ _ => .cap z
  | .pivot i _ => .pivot i
  | .base _ => .pivot 0

def laneB (s : Spot X C) : Lane := ⟨readLine false s % 4, Nat.mod_lt _ (by decide)⟩
def priorColumn (k : Lane) : Fin 3 := ⟨k.val-1,by omega⟩
def strip (j : Fin 3) (k : Lane) : Lane :=
  if down (Core.high j) then k else reverseLane k

def lockedBand (u : FrameSpec X C) (z : Tip C) (k : Lane) : Piece X C :=
  match z with
  | .cap (.wing i c) =>
    if c=0 then .bridge (.box i false) k
    else .box i (.cross (priorColumn c) (strip (priorColumn c) k))
  | .cap (.frame v) => .bridge (.frame (u.topColumn v)) k
  | .pivot i => .bridge (.box i true) k

def lockedKey (u : FrameSpec X C) (s t : Spot X C) : Piece X C :=
  match s with
  | .base (.main v) => .frame (.link (u.order.next v))
  | .base (.aux j i) => .frame (.backAux (j,i))
  | _ =>
    let k := laneB s
    lockedBand u (if down k then tap s else tap t) k

def lockedBack : Piece X C → Bool
  | .bridge _ k => !down k
  | .box _ (.cross j k) => down (strip j k)
  | _ => false

def locked (u : FrameSpec X C) (s t : Spot X C) : Route X C :=
  ⟨lockedKey u s t, lockedBack (lockedKey u s t)⟩

theorem locked_back {s' t' : Spot X C}
    (e : (locked u s t).piece=(locked u s' t').piece) :
    (locked u s t).back=(locked u s' t').back := congrArg lockedBack e

theorem tap_tip (p : Tip C) (b : Bool) (k : Lane) :
    tap (tipAt (X:=X) p b k)=p := by cases p <;> rfl

theorem strip_back (j : Fin 3) (k : Lane) : strip j (strip j k)=k := by
  unfold strip
  split
  · rfl
  exact reverse_twice _

theorem laneB_match (p q : Tip C) (k : Lane) :
    laneB (X:=X) (matchB p q k)=k := by
  apply Fin.ext
  change readLine false (matchB (X:=X) p q k) % 4=k.val
  rw [read_B,Nat.mod_eq_of_lt k.isLt]

theorem lockedKey_band (u : FrameSpec X C) (p q : Tip C) (k : Lane) :
    lockedKey u (matchB p q k) (matchA p q k) = lockedBand u p k := by
  have eq : lockedKey u (matchB p q k) (matchA p q k) =
      lockedBand u (if down (laneB (X:=X) (matchB p q k)) then tap (matchB (X:=X) p q k)
        else tap (matchA (X:=X) p q k)) (laneB (X:=X) (matchB p q k)) := by
    generalize h : matchB (X:=X) p q k=z
    cases z
    · exact False.elim (base_ne_B _ _ _ _ h.symm)
    · rfl
    rfl
  rw [eq,laneB_match]
  cases h : down k <;> simp [matchA,matchB,h,tap_tip]

theorem locked_through (u : FrameSpec X C) (k : Lane) (ok : eligible true p) :
    locked u (matchB p q k) (matchA p q k) =
      ⟨.bridge (station u.topColumn p) k,!down k⟩ := by
  rw [locked,lockedKey_band]
  cases p with
  | pivot => rfl
  | cap v =>
    cases v with
    | frame => rfl
    | wing i c =>
      change c=0 at ok
      subst c
      rfl

theorem locked_inside (u : FrameSpec X C) (i : Nat) (j : Fin 3) (k : Lane) :
    locked u
      (matchB (.cap (.wing i (Core.high j))) (.cap (.wing i (Core.low j))) k)
      (matchA (.cap (.wing i (Core.high j))) (.cap (.wing i (Core.low j))) k) =
      ⟨.box i (.cross j (strip j k)),down k⟩ := by
  rw [locked,lockedKey_band]
  have eq : priorColumn (Core.high j)=j := Fin.ext rfl
  have ne : Core.high j ≠ 0 := by
    intro e
    have := congrArg Fin.val e
    simp [Core.high] at this
  simp only [lockedBand,if_neg ne,eq,lockedBack,strip_back]


variable [DecidableEq X] [DecidableEq C]

theorem lockFrom (h : a.Valid u cs.length) (g : eligible true p) (k : Lane) :
    Bridge.fullStart cs k (station u.topColumn p) =
      Scene.loc a cs (place (!down k) (tipAt p true k)) := by
  cases p with
  | cap tag =>
    cases tag with
    | frame z => rcases lane_cases k with rfl|rfl|rfl|rfl <;> exact (h.up _ _).symm
    | wing i c =>
      change c=0 at g
      subst c
      rcases lane_cases k with rfl|rfl|rfl|rfl <;> rfl
  | pivot i => rcases lane_cases k with rfl|rfl|rfl|rfl <;> rfl

theorem lockTo (h : a.Valid u cs.length) (g : eligible false q) (k : Lane) :
    Bridge.fullFinish cs k (station u.botColumn q) =
      Scene.loc a cs (place (down k) (tipAt q false k)) := by
  cases q with
  | cap tag =>
    cases tag with
    | frame z => rcases lane_cases k with rfl|rfl|rfl|rfl <;> exact (h.down _ _).symm
    | wing i c =>
      change c=3 at g
      subst c
      rcases lane_cases k with rfl|rfl|rfl|rfl <;> rfl
  | pivot i => rcases lane_cases k with rfl|rfl|rfl|rfl <;> rfl

def rootSpot (u : FrameSpec X C) : Spot X C := .base (.main (.var u.root))

def Anchored (u : FrameSpec X C) (a : FrameDrawing X C) (cs : List Nat) (s t : Spot X C) :=
  let r := locked u s t
  r.piece.ok u.columns cs.length ∧ ¬freePiece r.piece ∧
    (r.path a cs).start=(if t=rootSpot u then origin else Scene.loc a cs (place false s)) ∧
    (r.path a cs).finish=Scene.loc a cs (place true t) ∧
    (t=rootSpot u → r=⟨.frame (.link (.var u.root)),false⟩)

theorem anchored_outer (h : a.Valid u cs.length) (sched : Bridge.Schedule u.columns cs)
    (road : Connected u cs p q) (k : Lane) :
    Anchored u a cs (matchB p q k) (matchA p q k) := by
  have ne : matchA (X:=X) p q k≠rootSpot u := Ne.symm (base_ne_A _ _ _ _)
  have start := (Bridge.full_start sched road.valid k).trans (lockFrom h road.left k)
  have finish := Bridge.full_finish sched road.valid k
  rw [road.goes] at finish
  have stop := finish.trans (lockTo h road.right k)
  simp only [Anchored,locked_through u k road.left,if_neg ne]
  refine ⟨road.valid,by exact id,?_,?_,fun e => False.elim (ne e)⟩
  · cases e : down k
    · simpa [Route.path,Scene.line,matchB,e] using stop
    simpa [Route.path,Scene.line,matchB,e] using start
  cases e : down k
  · simpa [Route.path,Scene.line,matchA,e] using start
  simpa [Route.path,Scene.line,matchA,e] using stop


theorem box_steps (j : Fin 3) : j=0 ∨ j=1 ∨ j=2 := by
  have h := j.isLt
  rcases (show j.val=0 ∨ j.val=1 ∨ j.val=2 by omega) with h|h|h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  exact Or.inr (Or.inr (Fin.ext h))

theorem insideFrom (a : FrameDrawing X C) (cs : List Nat) (i : Nat) (j : Fin 3) (k : Lane) :
    Core.last (center i (Bridge.col cs i)) (.cross j (strip j k)) =
      Scene.loc a cs (place (!down k) (tipAt (.cap (.wing i (Core.high j))) true k)) := by
  rcases box_steps j with rfl|rfl|rfl <;> rcases lane_cases k with rfl|rfl|rfl|rfl <;> rfl

theorem insideTo (a : FrameDrawing X C) (cs : List Nat) (i : Nat) (j : Fin 3) (k : Lane) :
    Core.first (center i (Bridge.col cs i)) (.cross j (strip j k)) =
      Scene.loc a cs (place (down k) (tipAt (.cap (.wing i (Core.low j))) false k)) := by
  rcases box_steps j with rfl|rfl|rfl <;> rcases lane_cases k with rfl|rfl|rfl|rfl <;> rfl

theorem anchored_inside (a : FrameDrawing X C) (u : FrameSpec X C) {i : Nat}
    (hi : i < cs.length) (j : Fin 3) (k : Lane) :
    Anchored u a cs
      (matchB (.cap (.wing i (Core.high j))) (.cap (.wing i (Core.low j))) k)
      (matchA (.cap (.wing i (Core.high j))) (.cap (.wing i (Core.low j))) k) := by
  have ne : matchA (X:=X) (.cap (.wing i (Core.high j))) (.cap (.wing i (Core.low j))) k≠rootSpot u :=
    Ne.symm (base_ne_A _ _ _ _)
  have start := (coreLast _ _).trans (insideFrom a cs i j k)
  have stop := (coreFirst _ _).trans (insideTo a cs i j k)
  simp only [Anchored,locked_inside,if_neg ne]
  refine ⟨⟨hi,trivial⟩,by exact id,?_,?_,fun e => False.elim (ne e)⟩
  · cases e : down k
    · simpa [Route.path,Scene.line,matchB,e] using stop
    simpa [Route.path,Scene.line,matchB,e] using start
  cases e : down k
  · simpa [Route.path,Scene.line,matchA,e] using start
  simpa [Route.path,Scene.line,matchA,e] using stop

theorem anchored_frame (h : a.Valid u cs.length) (v : Bosboom.Node X C) :
    Anchored u a cs (.base v) (.base (frameNext u v)) := by
  cases v with
  | main x =>
    by_cases e : u.order.next x=.var u.root <;>
      simp [Anchored,locked,lockedKey,lockedBack,Route.path,Scene.line,Scene.loc,rootSpot,
        frameNext,h.head,h.tail,FrameSpec.head,FrameDrawing.startAt,FrameSpec.tail,
        place,Bosboom.Order.left,Piece.ok,freePiece,e]
  | aux j i =>
    simp [Anchored,locked,lockedKey,lockedBack,Route.path,Scene.line,Scene.loc,rootSpot,
      frameNext,h.head,h.tail,FrameSpec.head,FrameDrawing.startAt,FrameSpec.tail,
      place,Piece.ok,freePiece]

theorem locked_valid (h : a.Valid u cs.length) (sched : Bridge.Schedule u.columns cs)
    (f : Firm u cs s t) : Anchored u a cs s t := by
  cases f with
  | frame v => exact anchored_frame h v
  | through road k => exact anchored_outer h sched road k
  | inside hi j k => exact anchored_inside a u hi j k


theorem locked_ok (h : a.Valid u cs.length) (g : Bridge.Schedule u.columns cs)
    (f : Firm u cs s t) : (locked u s t).piece.ok u.columns cs.length :=
  (locked_valid h g f).1

theorem locked_free (h : a.Valid u cs.length) (g : Bridge.Schedule u.columns cs)
    (f : Firm u cs s t) : ¬ freePiece (locked u s t).piece :=
  (locked_valid h g f).2.1

theorem locked_start (h : a.Valid u cs.length) (g : Bridge.Schedule u.columns cs)
    (f : Firm u cs s t) :
    ((locked u s t).path a cs).start =
      (if t=.base (.main (.var u.root)) then origin else Scene.loc a cs (place false s)) :=
  (locked_valid h g f).2.2.1

theorem locked_finish (h : a.Valid u cs.length) (g : Bridge.Schedule u.columns cs)
    (f : Firm u cs s t) :
    ((locked u s t).path a cs).finish = Scene.loc a cs (place true t) :=
  (locked_valid h g f).2.2.2.1

theorem locked_root (h : a.Valid u cs.length) (g : Bridge.Schedule u.columns cs)
    (f : Firm u cs s t) (e : t=.base (.main (.var u.root))) :
    locked u s t=⟨.frame (.link (.var u.root)),false⟩ :=
  (locked_valid h g f).2.2.2.2 e

end Weave
