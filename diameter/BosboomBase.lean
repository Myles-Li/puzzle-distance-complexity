-- SPDX-License-Identifier: MIT
-- 图 6、9(b) 的实图。每个主位置对应一个 B→A 匹配对，变量两条同向弧，
-- 子句三个位置另有逆行的小圈。只在此阶段带端口互斥约束。
import WiringPlan
namespace Bosboom
open ArcNet Marked DirectedTRVB

inductive Three where
  | a | b | c
  deriving DecidableEq

open Three

def pred : Three → Three
  | a => c
  | b => a
  | c => b

def succ : Three → Three
  | a => b
  | b => c
  | c => a

theorem prev_next (i : Three) : pred (succ i) = i := by cases i <;> rfl
theorem next_prev (i : Three) : succ (pred i) = i := by cases i <;> rfl

abbrev Formula (X C : Type) := C → Three → X

def Sat {X C : Type} (F : Formula X C) (x : X → Bool) :=
  ∀ j, E (x (F j a)) (x (F j b)) (x (F j c))

inductive Main (X C : Type) where
  | var (x : X)
  | seg (j : C) (i : Three)
  deriving DecidableEq

inductive Node (X C : Type) where
  | main (s : Main X C)
  | aux (j : C) (i : Three)
  deriving DecidableEq

open Main Node

structure Order (X C : Type) where
  next : Main X C → Main X C
  prev : Main X C → Main X C
  left : ∀ s, prev (next s) = s
  right : ∀ s, next (prev s) = s
  reach : AllReach (Step next)
  no_loop : ∀ s, next s ≠ s
  ab : ∀ j, next (seg j a) = seg j b
  bc : ∀ j, next (seg j b) = seg j c

variable {X C : Type} (o : Order X C) (F : Formula X C)

def send : Arc (Node X C) → Arc (Node X C)
  | (main (var x), i) => (main (o.next (var x)),i)
  | (main (seg j t), false) => (main (o.next (seg j t)),false)
  | (main (seg j t), true) => (aux j (pred t),true)
  | (aux j t, true) => (main (o.next (seg j t)),true)
  | (aux j t, false) => (aux j (pred t),false)

def before : Main X C → Bool → Arc (Node X C)
  | var x, i => (main (var x),i)
  | seg j t, false => (main (seg j t),false)
  | seg j t, true => (aux j t,true)

def recv : Arc (Node X C) → Arc (Node X C)
  | (main v,i) => before (o.prev v) i
  | (aux j t,true) => (main (seg j (succ t)),true)
  | (aux j t,false) => (aux j (succ t),false)

theorem undo (e : Arc (Node X C)) : recv o (send o e) = e := by
  obtain ⟨v,i⟩ := e
  cases v with
  | main s => cases s <;> cases i <;> simp [send,recv,before,o.left,next_prev]
  | aux j t => cases i <;> simp [send,recv,before,o.left,next_prev]

theorem redo (e : Arc (Node X C)) : send o (recv o e) = e := by
  obtain ⟨v,i⟩ := e
  cases v with
  | main s =>
    have q (t : Main X C) (i : Bool) : send o (before t i) = (main (o.next t),i) := by
      cases t <;> cases i <;> rfl
    rw [recv,q,o.right]
  | aux j t => cases i <;> simp [send,recv,prev_next]

def base : Network (Node X C) where
  send := send o
  recv := recv o
  left := undo o
  right := redo o

theorem loopless : Loopless (base o) := by
  rintro ⟨v,i⟩
  cases v with
  | main s => cases s <;> cases i <;> simp [target,base,send,o.no_loop]
  | aux j t => cases i <;> cases t <;> simp [target,base,send,pred]

def connection (j : C) (i : Three) : Pair (Node X C) where
  a := (main (var (F j i)),true)
  b := (main (seg j i),false)
  ne := by simp

def constraints (cs : Enum C) : List (Pair (Node X C)) :=
  gather (fun j => [connection F j a,connection F j b,connection F j c]) cs.seq

def Rules (k : Arc (Node X C) → Bool) :=
  ∀ j i, k (main (var (F j i)),true) ≠ k (main (seg j i),false)

theorem rules (cs : Enum C) (k : Arc (Node X C) → Bool) :
    Good k (constraints F cs) ↔ Rules F k := by
  constructor
  · intro h j i
    exact h (connection F j i) (mem_gather.mpr ⟨j,cs.every j,by cases i <;> simp⟩)
  · intro h p hp
    obtain ⟨j,_,hm⟩ := mem_gather.mp hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact h j a
    · exact h j b
    · exact h j c

def signal (x : X → Bool) : Node X C → Bool
  | main (var m) => x m
  | main (seg j i) | aux j i => x (F j i)

def choice (x : X → Bool) (e : Arc (Node X C)) := e.2 == signal F x e.1

def decode (k : Arc (Node X C) → Bool) (m : X) := k (main (var m),true)

theorem chosen_out (x : X → Bool) : Out (choice F x) := by
  intro v
  simp [choice]

theorem chosen_in (x : X → Bool) : In (base o) (choice F x) := by
  intro v
  cases v with
  | main s =>
    cases h : o.prev s <;> simp [base,recv,before,h,choice,signal]
  | aux j i => simp [base,recv,choice,signal]

theorem chosen_good (x : X → Bool) : Rules F (choice F x) := by
  intro j i
  simp [choice,signal]

theorem decode_choice (x : X → Bool) : decode (choice F x) = x := by
  funext m
  simp [decode,choice,signal]

variable {o F} {k : Arc (Node X C) → Bool}

theorem restored (h : Full (base o) k) (r : Rules F k) :
    choice F (decode k) = k := by
  have eq (u v w : Bool) (uv : u ≠ v) (wv : w ≠ v) : u = w := by
    cases u <;> cases v <;> cases w <;> simp_all
  have sig (v : Node X C) : signal F (decode k) v = k (v,true) := by
    cases v with
    | main s =>
      cases s with
      | var m => rfl
      | seg j i => exact eq _ _ _ (r j i) (Ne.symm (h.out _))
    | aux j i =>
      have fork := h.inp (main (o.next (seg j i)))
      simp only [base,recv,o.left,before] at fork
      exact eq _ _ _ (r j i) (Ne.symm fork)
  funext e
  obtain ⟨v,i⟩ := e
  have hh := h.out v
  simp only [choice,sig]
  cases i <;> cases ha : k (v,false) <;> cases hb : k (v,true) <;> simp_all

end Bosboom

