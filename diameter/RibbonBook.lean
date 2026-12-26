-- SPDX-License-Identifier: MIT
-- 按可检查的地址表进行实际图变换。模板变量只固定布线外框、层列号与初始端口约束。
import RibbonCursor
namespace Weave
open ArcNet Wire Site Marked RibbonLayout Bosboom
variable {X C A : Type}

structure Job (X C : Type) where
  u : FrameSpec X C
  cs : List Nat
  initial : List (Pair (Node X C))
  schedule : Bridge.Schedule u.columns cs

def Job.desc (j : Job X C) : Spec X C := ⟨j.u.owner,j.u.initial,j.u.later⟩

structure Sheet (j : Job X C) (w : List (Band C)) (t c : Nat)
    (A : Type) [DecidableEq A] where
  net : Network A
  mark : Node X C → A
  lines : List (Item A C)
  map : Places X C A
  code : Plan (base j.u.order) j.initial net (pairs lines) mark
  spec : keys lines = w
  slots : Slots j.desc net map lines
  rem : Remembers map mark
  ties : code.ties = t
  cols : code.columns = c

structure Closed (j : Job X C) (w : List (Band C)) (t c : Nat) where
  T : Type
  eq : DecidableEq T
  book : @Sheet X C j w t c T eq
  fixed : Fixed book.map (Firm j.u j.cs)

structure Open (j : Job X C) (w : List (Band C)) (t c : Nat) (p : Tip C) (z : Tag C) where
  T : Type
  eq : DecidableEq T
  book : letI := eq; Sheet j w t c (Site T)
  front : Cursor book.map (Firm j.u j.cs) p z

structure Cut (xs : List (Item A C)) (l : List (Band C)) (v : Band C) (r : List (Band C)) where
  left : List (Item A C)
  item : Item A C
  right : List (Item A C)
  exact : xs = left ++ item::right
  leftKey : keys left = l
  itemKey : item.key = v
  rightKey : keys right = r

def divide (xs : List (Item A C)) (l : List (Band C)) (v : Band C) (r : List (Band C))
    (h : keys xs = l ++ v::r) : Cut xs l v r :=
  match xs,l with
  | [],[] => by contradiction
  | [],_::_ => by contradiction
  | x::xs,[] => by
    have eq : x.key::keys xs = v::r := h
    exact ⟨[],x,xs,rfl,rfl,(List.cons.inj eq).1,(List.cons.inj eq).2⟩
  | x::xs,w::l => by
    have eq : x.key::keys xs = w::(l ++ v::r) := h
    let a := divide xs l v r (List.cons.inj eq).2
    exact ⟨x::a.left,a.item,a.right,congrArg (List.cons x) a.exact,
      by rw [keys_cons,(List.cons.inj eq).1,a.leftKey],a.itemKey,a.rightKey⟩

variable {j : Job X C} {w l r : List (Band C)} {v : Band C} {t c : Nat} {p : Tip C}
    {z : Tag C}

def Closed.resize (b : Closed j w t c) {w' : List (Band C)} {t' c' : Nat}
    (ew : w = w') (et : t = t') (ec : c = c') : Closed j w' t' c' :=
  ew ▸ et ▸ ec ▸ b

def Open.resize (b : Open j w t c p z) {w' : List (Band C)} {t' c' : Nat}
    (ew : w = w') (et : t = t') (ec : c = c') : Open j w' t' c' p z :=
  ew ▸ et ▸ ec ▸ b

def Open.finish (b : Open j w t c p z) (h : Bundle (Firm j.u j.cs) p (.cap z)) :
    Closed j w t c :=
  letI := b.eq
  ⟨Site b.T,inferInstance,b.book,cursor_close b.front h⟩

theorem front_reorder {A : Type} {xs : List (Item A C)}
    {l : List (Band C)} {v : Band C} {r : List (Band C)} (a : Cut xs l v r) :
    ∀ e, e ∈ pairs xs ↔ e ∈ a.item.p :: (pairs a.left ++ pairs a.right) := by
  intro e
  have q := congrArg (fun s => e ∈ pairs s) a.exact
  apply Iff.trans (Iff.of_eq q)
  simp only [pairs_join,pairs_cons,List.mem_cons,DirectedTRVB.mem_plus,or_left_comm]

def Closed.connect (b : Closed j (l ++ v::r) t c) :
    Open j (l ++ r) (t+1) c (.cap v.1) v.2 := by
  letI := b.eq
  let a := divide b.book.lines l v r b.book.spec
  let q := (b.book.code.reorder (front_reorder a)).tie (retains a.left a.item a.right)
  have k : keys (remains a.left a.item a.right) = l ++ r := by
    rw [remains,keys_join,keys_move,keys_move,a.leftKey,a.rightKey]
  have ok := b.book.slots
  rw [a.exact] at ok
  refine ⟨b.T,b.eq,⟨_,_,_,inserted b.book.map a.item.key,q,k,insert_slots ok,
    rem_insert _ b.book.rem,congrArg Nat.succ b.book.ties,b.book.cols⟩,?_⟩
  have z := cursor_open b.fixed a.item.key
  have fixed {g : Band C} (e : a.item.key = g) :
      Cursor (inserted b.book.map a.item.key) (Firm j.u j.cs) (.cap g.1) g.2 := by
    rw [←e]
    exact z
  exact fixed a.itemKey

def Closed.push (b : Closed j (l ++ v::r) t c)
    (wire : Bundle (Firm j.u j.cs) (.cap v.1) (.cap v.2)) : Closed j (l ++ r) (t+1) c :=
  b.connect.finish wire

def splitKeys (i : Nat) (v : Band C) : List (Band C) :=
  [(v.1,.wing i 3),(.wing i 3,.wing i 2),(.wing i 2,.wing i 1),
   (.wing i 1,.wing i 0),(.wing i 0,v.2)]

theorem fan_keys (i : Nat) (y : Item (Site A) C) : keys (fan i y) = splitKeys i y.key := rfl

def Open.extend (b : Open j (l ++ v::r) t c p z) (i : Nat)
    (h : Bundle (Firm j.u j.cs) p (.pivot i)) :
    Open j (l ++ (splitKeys i v ++ r)) t (c+1) (.pivot i) z := by
  letI := b.eq
  let a := divide b.book.lines l v r b.book.spec
  let q := (b.book.code.reorder (front_reorder a)).cross
  let q' := q.reorder (spread_edges i a.left a.right a.item)
  have k : keys (spread i a.left a.item a.right) = l ++ (splitKeys i v ++ r) := by
    rw [spread,keys_join,keys_move,keys_join,fan_keys,keys_move,a.leftKey,a.itemKey,a.rightKey]
  have ok := b.book.slots
  rw [a.exact] at ok
  exact ⟨Site b.T,inferInstance,⟨_,_,_,stretched i b.book.map,q',k,stretch_slots i ok,
    rem_stretch i b.book.rem,b.book.ties,congrArg Nat.succ b.book.cols⟩,cursor_step b.front h⟩

end Weave


