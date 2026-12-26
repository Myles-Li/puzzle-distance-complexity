-- SPDX-License-Identifier: MIT
import BeltCycle
/-!
三行带的顺序编码。用一张不重叠的槽表执行若干圈。
两条顺序第一次分叉时用同一个真实标签作见证，不需要从末盘逆算所有圈号。
-/
open ClearRows OptimalSearch Parking
namespace Belt
variable {T : Type} {d : Data T} {x y z : Box T} {a u w c r j v q : Int}
  {cs ds : List Int}

inductive Order : Int → Int → List Int → Prop
  | nil (u w : Int) : Order u w []
  | cons {u w c : Int} {cs : List Int}
      (good : Slot u w c) (apart : ∀ e, e ∈ cs → c ≠ e ∧ c+1 ≠ e)
      (tail : Order (u+1) (w-1) cs) : Order u w (c::cs)

def tours (a u w : Int) : List Int → P → P
  | [], p => p
  | c::cs,p => tours a (u+1) (w-1) cs (lap a u w c p)

def finish (x : Box T) (a u w : Int) (cs : List Int) : Box T :=
  (fun i => tours a u w cs (x.1 i),(a,u+cs.length))

theorem finish_cons {p : Box T} (act : ∀ i, p.1 i = lap a u w c (x.1 i)) :
    finish x a u w (c::cs) = finish p a (u+1) (w-1) cs := by
  apply Prod.ext
  · funext i
    simp [finish,tours,act i]
  · simp [finish]
    omega

theorem play (seq : Order u w cs) (l : LaneOK d a u w)
    (ok : Solid d.n x) (blank : x.2=(a,u)) (rdy : Ready d a u w x) :
    Paid d x (finish x a u w cs) (cs.length*(2*d.n+3)) (cs.length*4) 0 := by
  induction seq generalizing x with
  | nil u w =>
    have h : finish x a u w [] = x := by
      apply Prod.ext
      · rfl
      · simp [finish,blank]
    simpa [h] using stay d ok
  | @cons u w c cs s _ _ ih =>
    obtain ⟨p,pc,b,act,nextR⟩ := cycle s l ok blank rdy
    have rest := ih l.inner pc.solid b nextR
    rw [finish_cons act,List.length_cons,Nat.succ_mul cs.length,Nat.succ_mul cs.length]
    exact (pc.trans rest).widen (by omega) (by omega) (by decide)

theorem tours_other (seq : Order u w cs) (ne : r≠a) (nc : r≠a-1) (nb : r≠a+1) :
    tours a u w cs (r,j) = (r,j) := by
  induction seq with
  | nil => rfl
  | cons _ _ _ ih => rw [tours,lapOther ne nc nb,ih]

theorem archive_safe (seq : Order u w cs)
    (ap : ∀ e, e ∈ cs → q ≠ e ∧ q+1 ≠ e) (a : Int) :
    tours a u w cs (a-1,q+1) = (a-1,q+1) := by
  induction seq with
  | nil => rfl
  | @cons u w c cs s _ _ ih =>
    obtain ⟨p,f⟩ := ap c (by simp)
    rw [tours,kept s f p]
    exact ih (fun e m => ap e (by simp [m]))

theorem tours_left (seq : Order u w cs) {p : P} (lt : Left a u q p) :
    (tours a u w cs p).2 ≤ q := by
  induction seq generalizing p with
  | nil => exact lt.1
  | cons s _ _ ih => rw [tours]; exact ih (left_lap s lt)

theorem first_split (s : Slot u w c) (ap : ∀ e, e ∈ cs → c ≠ e ∧ c+1 ≠ e)
    (s1 : Order (u+1) (w-1) cs)
    (t : Slot u w q) (s2 : Order (u+1) (w-1) ds)
    (ne : c ≠ q) (a : Int) :
    tours a u w (c::cs) (a,c+1) = (a-1,c+1) ∧
    tours a u w (q::ds) (a,c+1) ≠ (a-1,c+1) := by
  constructor
  · rw [tours,deposited s,archive_safe s1 ap]
  · intro eq
    rw [tours] at eq
    have e := tours_left s2 (skipped t s ne a)
    rw [eq] at e
    simp only at e
    omega

theorem inject_order (s : Order u w cs) (t : Order u w ds) (len : cs.length = ds.length)
    (ne : cs ≠ ds) (l : LaneOK d a u w) (ok : Solid d.n x)
    (blank : x.2=(a,u)) (rdy : Ready d a u w x) :
    ∃ i v, 1<v ∧ (finish x a u w cs).1 i = (a-1,v) ∧
      (finish x a u w ds).1 i ≠ (a-1,v) := by
  induction s generalizing x ds with
  | nil => cases ds with
           | nil => contradiction
           | cons => simp at len
  | @cons u w c cs sc ap s ih =>
    cases t with
    | nil => simp at len
    | @cons _ _ q ds sq _ t =>
      by_cases same : c=q
      · subst q
        obtain ⟨p,paid,b,act,future⟩ := cycle sc l ok blank rdy
        rw [finish_cons act,finish_cons (cs:=ds) act]
        exact ih t (by simpa using len) (fun e => ne (e ▸ rfl)) l.inner paid.solid b future
      · have lo := sc.left
        have hi := sc.right
        have out := l.outerL
        have le := l.start
        have legal : InBoard d.n (a,c+1) := l.cell (by omega) (by omega)
        have diff : (a,c+1) ≠ x.2 := by rw [blank]; simp; omega
        obtain ⟨i,hit⟩ := ok.2 _ legal diff
        refine ⟨i,c+1,by omega,?_⟩
        simp only [finish,hit]
        exact first_split sc ap s sq t same a

#print axioms inject_order
end Belt

