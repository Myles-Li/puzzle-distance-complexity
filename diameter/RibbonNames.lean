-- SPDX-License-Identifier: MIT
-- 编译过程中的顶点地址。A、B 各有一份同名地址，实际坐标分别读取。
-- 异或带高端为 top 或左翼，低端为 bottom 或右翼。槽号从头到尾保留。
import RibbonPorts
namespace Weave
open ArcNet Bosboom Marked
abbrev Lane := Fin 4

inductive Tag (C : Type) where
  | frame (z : Ribbon.Port C)
  | wing (i : Nat) (k : Lane)
  deriving DecidableEq

inductive Spot (X C : Type) where
  | base (v : Node X C)
  | pivot (i : Nat) (k : Lane)
  | cap (tag : Tag C) (upper second : Bool)
  deriving DecidableEq

structure Spec (X C : Type) where
  owner : Ribbon.Port C → X
  initial : X → Ribbon.Port C
  later : Ribbon.Port C → Option (Ribbon.Port C)

variable {X C A B : Type}

abbrev Side (C : Type) := Tag C × Bool
abbrev Band (C : Type) := Tag C × Tag C
abbrev Plug (X C : Type) := Arc (Spot X C)

def lead (s : Side C) : Plug X C := (.cap s.1 s.2 false,s.2)
def ender (s : Side C) : Plug X C := (.cap s.1 s.2 true,s.2)

def Spec.endAt (d : Spec X C) : Side C → Plug X C
  | (.frame z,true) => match d.later z with
    | none => (.base (.main (.var (d.owner z))),true)
    | some w => lead (.frame w,true)
  | (.frame z,false) => (.base (.main (.seg z.1 z.2)),false)
  | (.wing i k,b) => (.pivot i k,!b)

def Spec.send (d : Spec X C) : Plug X C → Plug X C
  | (.base (.main (.var x)),false) => (.base (.main (.var x)),false)
  | (.base (.main (.var x)),true) => lead (.frame (d.initial x),true)
  | (.base (.main (.seg j t)),false) => lead (.frame (j,t),false)
  | (.base (.main (.seg j t)),true) => (.base (.aux j t),true)
  | (.base (.aux j t),false) => (.base (.aux j t),false)
  | (.base (.aux j t),true) => (.base (.main (.seg j t)),true)
  | (.pivot i k,r) => lead (.wing i k,!r)
  | (.cap u b false,r) => (.cap u b (r == b),r)
  | (.cap u b true,r) =>
      if r = b then d.endAt (u,b) else (.cap u b true,r)

-- 以待装端口序列补全当前可选弧。空序列表示已经出现最终的直接可选弧。
def Trail (d : Spec X C) (s : Plug X C) : List (Side C) → Plug X C → Prop
  | [],v => d.send s = v
  | h::t,v => d.send s = lead h ∧ Trail d (ender h) t v

theorem splice {d : Spec X C} {s v : Plug X C} {l r : List (Side C)} {h : Side C} :
    Trail d s (l ++ h::r) v ↔ Trail d s l (lead h) ∧ Trail d (ender h) r v := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    change Trail d s (a :: (l ++ h::r)) v ↔ _
    rw [Trail,ih,Trail,and_assoc]

structure Item (A C : Type) where
  p : Pair A
  key : Band C

def Item.moves (x : Item A C) (m : Arc A → Arc B) (inj : Injective m) : Item B C :=
  ⟨⟨m x.p.a,m x.p.b,fun h => x.p.ne (inj h)⟩,x.key⟩

def goods (m : Arc A → Arc B) (inj : Injective m) (xs : List (Item A C)) :=
  xs.map (fun x => x.moves m inj)

def pairs (xs : List (Item A C)) := xs.map Item.p
def keys (xs : List (Item A C)) := xs.map Item.key

def inlets [DecidableEq A] (e : Arc A) (x : Item A C) : List (Side C) :=
  if e = x.p.a then [(x.key.1,true)]
  else if e = x.p.b then [(x.key.2,false)] else []

def queue [DecidableEq A] (e : Arc A) : List (Item A C) → List (Side C)
  | [] => []
  | x::xs => inlets e x ++ queue e xs

@[simp] theorem pairs_cons (x : Item A C) (l : List (Item A C)) :
    pairs (x::l) = x.p :: pairs l := rfl

@[simp] theorem keys_cons (x : Item A C) (l : List (Item A C)) :
    keys (x::l) = x.key :: keys l := rfl

@[simp] theorem pairs_join (l r : List (Item A C)) :
    pairs (l ++ r) = pairs l ++ pairs r := List.map_append ..

@[simp] theorem keys_join (l r : List (Item A C)) :
    keys (l ++ r) = keys l ++ keys r := List.map_append ..

@[simp] theorem keys_move (m : Arc A → Arc B) (inj : Injective m) (l : List (Item A C)) :
    keys (goods m inj l) = keys l := by simp [keys,goods,List.map_map,Function.comp_def,Item.moves]

variable [DecidableEq A] [DecidableEq B]

@[simp] theorem queue_join (e : Arc A) (l r : List (Item A C)) :
    queue e (l ++ r) = queue e l ++ queue e r := by
  induction l with
  | nil => simp [queue]
  | cons x l ih => simp [queue,ih,List.append_assoc]

theorem queue_move (m : Arc A → Arc B) (inj : Injective m) (e : Arc A)
    (l : List (Item A C)) : queue (m e) (goods m inj l) = queue e l := by
  have eq (x : Arc A) : m e = m x ↔ e = x := ⟨fun h => inj h,congrArg _⟩
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [goods,List.map_cons,queue,queue]
    change inlets (m e) _ ++ queue (m e) (goods m inj l) = _
    rw [ih]
    simp [inlets,Item.moves,eq]

theorem queue_off (m : Arc A → Arc B) (inj : Injective m) (e : Arc B)
    (h : ∀ u, e ≠ m u) (l : List (Item A C)) : queue e (goods m inj l) = [] := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [goods,List.map_cons,queue]
    change inlets e _ ++ queue e (goods m inj l) = _
    rw [ih]
    simp [inlets,Item.moves,h]

structure Places (X C A : Type) where
  src : A → Spot X C
  dst : A → Spot X C

def Slots (d : Spec X C) (g : Network A) (s : Places X C A) (l : List (Item A C)) :=
  ∀ e : Arc A, Trail d (mapArc s.src e) (queue e l) (mapArc s.dst (g.send e))

def Remembers (s : Places X C A) (φ : Node X C → A) :=
  ∀ x v, s.src x = .base v ↔ x = φ v

def Fixed (s : Places X C A) (R : Spot X C → Spot X C → Prop) :=
  ∀ x, R (s.dst x) (s.src x)

def basePlaces (o : Order X C) : Places X C (Node X C) where
  src := Spot.base
  dst
    | .main v => .base (.main (o.prev v))
    | .aux j t => .base (.aux j (succ t))

def startItem (F : Formula X C) (z : Ribbon.Port C) : Item (Node X C) C :=
  ⟨connection F z.1 z.2,(.frame z,.frame z)⟩

def prepare (F : Formula X C) (xs : DirectedTRVB.Enum X) (cs : DirectedTRVB.Enum C)
    [DecidableEq X] [DecidableEq C] :=
  (Ribbon.top F xs cs).seq.map (startItem F)

end Weave

