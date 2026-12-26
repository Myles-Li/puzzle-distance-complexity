-- SPDX-License-Identifier: MIT
-- 一个正反端口查询最多沿布线历史回溯一次。特别是逆向进入旧点时，
-- 先拿到一次旧回答，再与两个被改写的槽比较，避免把相同递归分支重复求值。
import RibbonMeter
namespace ArcNet.Probe
open Wire Wire.Site Marked
variable {A B : Type}

structure Answer (A : Type) where
  edge : Arc A
  calls : Nat

def Answer.next (a : Answer A) (f : Arc A → Arc B) : Answer B :=
  ⟨f a.edge,a.calls+1⟩

def stop (e : Arc A) : Answer A := ⟨e,1⟩

def original (g : Network A) (back : Bool) (e : Arc A) :=
  if back then g.recv e else g.send e

def Agrees (q : Arc A → Answer A) (g : Network A) (back : Bool) (n : Nat) :=
  ∀ e, (q e).edge = original g back e ∧ (q e).calls ≤ n

variable [DecidableEq A]

def redirect (p : Pair A) (e : Arc A) : Arc (Site A) :=
  if e=p.a then (top,true) else if e=p.b then (bot,false) else prior e

def tie (p : Pair A) (b : Bool) (q : Arc A → Answer A) :
    Arc (Site A) → Answer (Site A)
  | (old x,i) =>
      if b then (q (x,i)).next (redirect p)
      else if (x,i)=p.a then stop (bot,true)
      else if (x,i)=p.b then stop (top,false)
      else (q (x,i)).next prior
  | (top,true) => if b then stop (high,true) else (q p.a).next prior
  | (top,false) => stop (if b then prior p.b else (high,false))
  | (high,true) => stop (if b then (low,true) else (top,true))
  | (high,false) => stop (if b then (top,false) else (low,false))
  | (low,true) => stop (if b then (bot,true) else (high,true))
  | (low,false) => stop (if b then (high,false) else (bot,false))
  | (bot,true) => stop (if b then prior p.a else (low,true))
  | (bot,false) => if b then stop (low,false) else (q p.b).next prior

theorem tie_agrees {q : Arc A → Answer A} {g : Network A} {b : Bool} {n : Nat}
    (a : Agrees q g b n) (p : Pair A) :
    Agrees (tie p b q) (Wire.add g p) b (n+1) := by
  rintro ⟨x,i⟩
  cases x with
  | old x =>
    obtain ⟨e,c⟩ := a (x,i)
    cases b
    · change (tie p false q (old x,i)).edge = Wire.send g p (prior (x,i)) ∧ _
      rw [send_prior]
      simp only [tie,original,Bool.false_eq_true,if_false] at e ⊢
      split
      · exact ⟨rfl,Nat.succ_le_succ (Nat.zero_le _)⟩
      split
      · exact ⟨rfl,Nat.succ_le_succ (Nat.zero_le _)⟩
      exact ⟨congrArg prior e,Nat.succ_le_succ c⟩
    · change (tie p true q (old x,i)).edge = Wire.recv g p (prior (x,i)) ∧ _
      rw [recv_prior]
      exact ⟨congrArg (redirect p) e,Nat.succ_le_succ c⟩
  | _ => cases b <;> cases i <;> first
    | exact ⟨rfl,Nat.succ_le_succ (Nat.zero_le _)⟩
    | exact ⟨congrArg prior (a p.a).1,Nat.succ_le_succ (a p.a).2⟩
    | exact ⟨congrArg prior (a p.b).1,Nat.succ_le_succ (a p.b).2⟩

open Fork

def fork (b : Bool) (q : Arc (Site A) → Answer (Site A))
    (e : Arc (Site (Site A))) : Answer (Site (Site A)) :=
  let x := alternate.back e
  if b then
    match x.1 with
    | old y => (q (y,x.2)).next (fun t => alternate.edge (Fork.image t))
    | _ => stop (alternate.edge (prior (drop x.1,x.2)))
  else
    match x.1 with
    | old top => stop (alternate.edge (top,x.2))
    | old high => stop (alternate.edge (high,x.2))
    | old low => stop (alternate.edge (low,x.2))
    | old bot => stop (alternate.edge (bot,x.2))
    | _ => (q (drop x.1,x.2)).next (fun t => alternate.edge (prior t))

theorem fork_agrees {q : Arc (Site A) → Answer (Site A)} {g : Network (Site A)}
    {b : Bool} {n : Nat} (a : Agrees q g b n) :
    Agrees (fork b q) (column g) b (n+1) := by
  intro e
  unfold fork original
  simp only [column,Iso.relabel,Fork.add]
  generalize alternate.back e = u
  obtain ⟨x,i⟩ := u
  cases x
  case' old y => cases y
  all_goals
    cases b
    all_goals
      first
      | exact ⟨rfl,Nat.succ_le_succ (Nat.zero_le _)⟩
      | exact ⟨congrArg (fun t => alternate.edge (Fork.image t)) (a _).1,Nat.succ_le_succ (a _).2⟩
      | exact ⟨congrArg (fun t => alternate.edge (prior t)) (a _).1,Nat.succ_le_succ (a _).2⟩

variable {g : Network A} {l : List (Pair A)}
    {f : Network B} {r : List (Pair B)} {φ : A → B}

def query {B : Type} {f : Network B} {r : List (Pair B)} {φ : A → B}
    (p : Plan g l f r φ) (b : Bool) : Arc B → Answer B :=
  match p with
  | .start => fun e => stop (original g b e)
  | .reorder step _ => query step b
  | @Plan.tie _ _ _ _T _eq _F x _r _s _φ0 step _ => tie x b (query step b)
  | .cross step => fork b (query step b)

theorem agrees (p : Plan g l f r φ) (b : Bool) :
    Agrees (query p b) f b (p.ties+p.columns+1) := by
  induction p with
  | start => exact fun e => ⟨rfl,Nat.le_refl _⟩
  | reorder _ _ ih => exact ih
  | tie step _ ih =>
    simp only [Plan.ties,Plan.columns]
    rw [Nat.add_right_comm step.ties 1 step.columns]
    exact tie_agrees ih _
  | cross _ ih => exact fork_agrees ih

def network (p : Plan g l f r φ) : Network B where
  send e := (query p false e).edge
  recv e := (query p true e).edge
  left e := by dsimp only; rw [(agrees p false e).1,(agrees p true _).1]; exact f.left _
  right e := by dsimp only; rw [(agrees p true e).1,(agrees p false _).1]; exact f.right _

theorem identical (p : Plan g l f r φ) : network p = f := by
  have a : (fun e => (query p false e).edge) = f.send := funext fun e => (agrees p false e).1
  have b : (fun e => (query p true e).edge) = f.recv := funext fun e => (agrees p true e).1
  cases f
  simp only [network] at a b ⊢
  congr

end ArcNet.Probe
#print axioms ArcNet.Probe.agrees
#print axioms ArcNet.Probe.identical


