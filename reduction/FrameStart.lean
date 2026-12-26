-- SPDX-License-Identifier: MIT
import FrameMain
import RibbonNames

/-! 标号接入。实际排程按上沿分组送到每条可选弧。
    从公式枚举推出装配前的全部端口序列，以及每条带的前后接续关系。 -/
namespace RibbonLayout.Frame
open TileCharge Bosboom Ribbon ArcNet DirectedTRVB Weave
variable {X C : Type}

def specKey (u : FrameSpec X C) : Weave.Spec X C :=
  ⟨u.owner,u.initial,u.later⟩

def sideAt (b : Bool) (z : Port C) : Side C := (.frame z,b)

def targetAt (x : X) : List (Port C) → Plug X C
  | [] => (.base (.main (.var x)),true)
  | z::_ => Weave.lead (sideAt true z)

def endVar (x : X) : Plug X C := (.base (.main (.var x)),true)
variable [DecidableEq X] [DecidableEq C]
variable (f : Formula X C) (xs : Enum X) (cs : Enum C) (root : X) (j₀ : C)

theorem one_group (x y : X) (l : List (Port C))
    (same : ∀ z, z∈l → f z.1 z.2=y) :
    queue (.main (.var x),true) (l.map (startItem f)) =
      if x=y then l.map (sideAt true) else [] := by
  induction l with
  | nil => simp [queue]
  | cons z l ih =>
    have h := same z (by simp)
    have more := ih (fun v t => same v (List.mem_cons_of_mem _ t))
    rw [List.map_cons,queue,more]
    by_cases eq : x=y <;>
      simp [inlets,startItem,connection,h,eq,sideAt]

theorem variable_rows (x : X) (l : List X) (clean : Apart l) :
    queue (.main (.var x),true) ((gather (group f cs) l).map (startItem f))=
      if x∈l then (group f cs x).map (sideAt true) else [] := by
  induction l with
  | nil => simp [gather,queue]
  | cons y r ih =>
    rw [gather,List.map_append,queue_join,ih clean.2,
      one_group f x y _ (fun z t => (group_mem f cs _ _).mp t)]
    by_cases eq : x=y
    · subst y; simp [clean.1]
    simp [eq]

theorem variable_queue (x : X) :
    queue (.main (.var x),true) (prepare f xs cs)=(group f cs x).map (sideAt true) := by
  simpa only [if_pos (xs.every x)] using variable_rows f cs x xs.seq xs.clean

theorem segment_rows (z : Port C) (l : List (Port C)) (clean : Apart l) :
    queue (.main (.seg z.1 z.2),false) (l.map (startItem f)) =
      if z∈l then [sideAt false z] else [] := by
  induction l with
  | nil => simp [queue]
  | cons y l ih =>
    rw [List.map_cons,queue,ih clean.2]
    by_cases eq : z=y
    · subst y
      simp [clean.1,inlets,startItem,connection,sideAt]
    have diff : ¬(z.1=y.1 ∧ z.2=y.2) := fun t => eq (Prod.ext t.1 t.2)
    simp [inlets,startItem,connection,eq,diff]

theorem segment_queue (z : Port C) :
    queue (.main (.seg z.1 z.2),false) (prepare f xs cs)=[sideAt false z] := by
  simpa only [if_pos ((top f xs cs).every z)] using
    segment_rows f z (top f xs cs).seq (top f xs cs).clean

theorem remaining (l : List (Port C)) (x : X) (j : C) (i : Three) (b : Bool) :
    queue (.main (.var x),false) (l.map (startItem f))=[] ∧
    queue (.main (.seg j i),true) (l.map (startItem f))=[] ∧
    queue (.aux j i,b) (l.map (startItem f))=[] := by
  induction l with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons z l ih =>
    simp [queue,inlets,startItem,connection,ih.1,ih.2.1,ih.2.2]


theorem after_one (x : X) (p : List (Port C)) (z : Port C) (r : List (Port C))
    (e : group f cs x=p++z::r) :
    (specKey (spec f xs cs root j₀)).send (ender (sideAt true z)) = targetAt x r := by
  have mem : z∈group f cs x := by simp [e,mem_plus]
  have owner := (group_mem _ _ _ _).mp mem
  have cl : Apart (group f cs x) := part_clean f x _ (slots cs).clean
  have next := (pos_split cl e).2.1
  change (match nextIn z (group f cs (f z.1 z.2)) with
    | none => ((.base (.main (.var (f z.1 z.2))),true) : Plug X C)
    | some w => Weave.lead (sideAt true w)) = _
  rw [owner,next]
  cases r <;> rfl

theorem follow_group (x : X) (p r : List (Port C)) (e : group f cs x=p++r)
    (s : Plug X C) (entry : (specKey (spec f xs cs root j₀)).send s=targetAt x r) :
    Trail (specKey (spec f xs cs root j₀)) s (r.map (sideAt true)) (endVar x) := by
  induction r generalizing p s with
  | nil => exact entry
  | cons z r ih =>
    refine ⟨entry,ih (p++[z]) (by simp [e,List.append_assoc]) _ ?_⟩
    exact after_one _ _ _ _ _ _ p z r e

theorem group_ready (used : Used f) (x : X) :
    Trail (specKey (spec f xs cs root j₀)) (endVar x)
      ((group f cs x).map (sideAt true)) (endVar x) := by
  refine follow_group _ _ _ _ _ _ [] _ rfl _ ?_
  change Weave.lead (sideAt true (Ring.first (group f cs x) (j₀,.a)))=targetAt x (group f cs x)
  cases h : group f cs x with
  | nil => exact False.elim (occupied f cs used x h)
  | cons => rfl

theorem startSlots (used : Used f) :
    let u := spec f xs cs root j₀
    Weave.Slots (specKey u) (Bosboom.base u.order) (Weave.basePlaces u.order)
      (Weave.prepare f xs cs) := by
  have rest := remaining f (top f xs cs).seq
  dsimp only
  intro a
  rcases a with ⟨v,b⟩
  rcases v with w|⟨j,i⟩
  · rcases w with x|⟨j,i⟩
    · cases b with
      | false =>
        rw [show queue (.main (.var x),false) (prepare f xs cs)=[] from (rest x j₀ .a false).1]
        simp [Trail,basePlaces,mapArc,Bosboom.base,Bosboom.send,Weave.Spec.send,Order.left]
      | true =>
        rw [variable_queue]
        simp only [mapArc,basePlaces,Bosboom.base,Bosboom.send,Order.left]
        exact group_ready f xs cs root j₀ used x
    · cases b with
      | false =>
        rw [show queue (.main (.seg j i),false) (prepare f xs cs)=[sideAt false (j,i)] from
          segment_queue f xs cs (j,i)]
        simp [Trail,mapArc,basePlaces,Bosboom.base,Bosboom.send,sideAt,Weave.lead,
          Weave.ender,Weave.Spec.send,Weave.Spec.endAt,Order.left]
      | true =>
        rw [show queue (.main (.seg j i),true) (prepare f xs cs)=[] from
          (rest root j i false).2.1]
        simp [Trail,mapArc,basePlaces,Bosboom.base,Bosboom.send,Weave.Spec.send,next_prev,Order.left]
  rw [show queue (.aux j i,b) (prepare f xs cs)=[] from (rest root j i b).2.2]
  cases b <;> simp [Trail,mapArc,basePlaces,Bosboom.base,Bosboom.send,Weave.Spec.send,next_prev,Order.left]


variable {I G : Type} [DecidableEq I] [DecidableEq G]
variable (d : AIG.Circuit I G) (is : Enum I) (gs : Enum G) (z : I)

def StartReady :=
  let u := spec f xs cs root j₀
  Weave.Slots (specKey u) (Bosboom.base u.order) (Weave.basePlaces u.order)
    (Weave.prepare f xs cs)

theorem aigStart :
    StartReady (AIG.formula d) (AIG.Frame.inputs is gs z) (AIG.constraints is gs)
      (AIG.Frame.anchor z) AIG.first :=
  startSlots (AIG.formula d) (AIG.Frame.inputs is gs z) (AIG.constraints is gs)
    (AIG.Frame.anchor z) AIG.first (inhabitedPositive (AIG.cnf d))

#print axioms startSlots
#print axioms aigStart

end RibbonLayout.Frame
