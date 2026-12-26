-- SPDX-License-Identifier: MIT
-- 图 7 的单根异或线。四横档就是四条匹配弧，六竖边分上下两个方向。
-- 任选两条不同弧，替换的端口置换与所有可行选择均显式给出。
import ArcNet
namespace ArcNet
open Marked

structure Pair (A : Type) where
  a : Arc A
  b : Arc A
  ne : a ≠ b

def Unequal {A : Type} (k : Arc A → Bool) (p : Pair A) := k p.a ≠ k p.b

namespace Wire
inductive Site (A : Type) where
  | old (x : A)
  | top
  | high
  | low
  | bot
  deriving DecidableEq

open Site
variable {A : Type}
def prior (e : Arc A) : Arc (Site A) := (old e.1,e.2)

theorem prior_inj : Injective (@prior A) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ e
  simp [prior] at e
  exact Prod.ext e.1 e.2

variable [DecidableEq A] (g : Network A) (p : Pair A)

def send : Arc (Site A) → Arc (Site A)
  | (old x,i) =>
    if (x,i) = p.a then (bot,true)
    else if (x,i) = p.b then (top,false)
    else prior (g.send (x,i))
  | (top,true) => prior (g.send p.a)
  | (top,false) => (high,false)
  | (high,true) => (top,true)
  | (high,false) => (low,false)
  | (low,true) => (high,true)
  | (low,false) => (bot,false)
  | (bot,true) => (low,true)
  | (bot,false) => prior (g.send p.b)

def recv : Arc (Site A) → Arc (Site A)
  | (old x,i) =>
    if g.recv (x,i) = p.a then (top,true)
    else if g.recv (x,i) = p.b then (bot,false)
    else prior (g.recv (x,i))
  | (top,true) => (high,true)
  | (top,false) => prior p.b
  | (high,true) => (low,true)
  | (high,false) => (top,false)
  | (low,true) => (bot,true)
  | (low,false) => (high,false)
  | (bot,true) => prior p.a
  | (bot,false) => (low,false)

theorem send_prior (e : Arc A) :
    send g p (prior e) = if e = p.a then (bot,true) else
      if e = p.b then (top,false) else prior (g.send e) := by cases e; rfl

theorem recv_prior (e : Arc A) :
    recv g p (prior e) = if g.recv e = p.a then (top,true) else
      if g.recv e = p.b then (bot,false) else prior (g.recv e) := by cases e; rfl

theorem backward (e : Arc (Site A)) : recv g p (send g p e) = e := by
  obtain ⟨x,i⟩ := e
  cases x with
  | old x =>
    change recv g p (send g p (prior (x,i))) = prior (x,i)
    rw [send_prior]
    split
    · rename_i h
      rw [h]
      rfl
    · split
      · rename_i h
        rw [h]
        rfl
      · rename_i ha hb
        simp [recv_prior,g.left,ha,hb]
  | top =>
    cases i
    · rfl
    · change recv g p (prior (g.send p.a)) = _
      rw [recv_prior,g.left,if_pos rfl]
  | bot =>
    cases i
    · change recv g p (prior (g.send p.b)) = _
      rw [recv_prior,g.left,if_neg (Ne.symm p.ne),if_pos rfl]
    · rfl
  | _ => cases i <;> rfl

theorem onward (e : Arc (Site A)) : send g p (recv g p e) = e := by
  obtain ⟨x,i⟩ := e
  cases x with
  | old x =>
    change send g p (recv g p (prior (x,i))) = prior (x,i)
    rw [recv_prior]
    split
    · rename_i h
      simp only [send,←h,g.right]
    · split
      · rename_i h
        simp only [send,←h,g.right]
      · rename_i ha hb
        simp [send_prior,ha,hb,g.right]
  | top =>
    cases i
    · change send g p (prior p.b) = _
      rw [send_prior,if_neg (Ne.symm p.ne),if_pos rfl]
    · rfl
  | bot =>
    cases i
    · rfl
    · change send g p (prior p.a) = _
      rw [send_prior,if_pos rfl]
  | _ => cases i <;> rfl

def add : Network (Site A) where
  send := send g p
  recv := recv g p
  left := backward g p
  right := onward g p

def extend (k : Arc A → Bool) (e : Arc (Site A)) : Bool :=
  match e.1 with
  | old x => k (x,e.2)
  | _ => if e.2 then k p.a else k p.b

def read (q : Arc (Site A) → Bool) (e : Arc A) := q (prior e)

theorem out_extend {k : Arc A → Bool} (ho : Out k) (ne : Unequal k p) :
    Out (extend p k) := by
  intro x
  cases x with
  | old x => exact ho x
  | _ => exact Ne.symm ne

theorem in_old (k : Arc A → Bool) (e : Arc A) :
    extend p k ((add g p).recv (prior e)) = k (g.recv e) := by
  change extend p k (recv g p (prior e)) = _
  rw [recv_prior]
  split
  · rename_i h
    rw [h]
    rfl
  · split
    · rename_i h
      rw [h]
      rfl
    · rfl

theorem inp_extend {k : Arc A → Bool} (hi : In g k) (ne : Unequal k p) :
    In (add g p) (extend p k) := by
  intro x
  cases x with
  | old x =>
    have h := hi x
    rw [←in_old g p k (x,false),←in_old g p k (x,true)] at h
    exact h
  | _ => exact Ne.symm ne

theorem local_reverse {q : Arc (Site A) → Bool} (h : Full (add g p) q) :
    Unequal (read q) p ∧ extend p (read q) = q := by
  have no (x y : Arc (Site A)) (xy : target (add g p) x = y.1)
      (yx : target (add g p) y = x.1) (xn : old p.a.1 ≠ x.1) (yn : old p.a.1 ≠ y.1) :
      ¬(q x = true ∧ q y = true) := two_cycle h xy yx _ xn yn
  have n₀ := no (top,false) (high,true) rfl rfl (by simp) (by simp)
  have n₁ := no (high,false) (low,true) rfl rfl (by simp) (by simp)
  have n₂ := no (low,false) (bot,true) rfl rfl (by simp) (by simp)
  have check : wireLocal (q (prior p.a)) (q (top,true)) (q (prior p.b)) (q (bot,false))
      (q (top,false)) (q (high,false)) (q (low,false))
      (q (high,true)) (q (low,true)) (q (bot,true)) = true := by
    have i₀ : q (prior p.b) ≠ q (high,true) := h.inp top
    have i₁ : q (top,false) ≠ q (low,true) := h.inp high
    have i₂ : q (high,false) ≠ q (bot,true) := h.inp low
    have i₃ : q (low,false) ≠ q (prior p.a) := h.inp bot
    have either (x y : Bool) (h : ¬(x = true ∧ y = true)) : x = false ∨ y = false := by
      cases x <;> cases y <;> simp_all
    simp [wireLocal,i₀,i₁,i₂,i₃,Ne.symm (h.out top),Ne.symm (h.out high),
          Ne.symm (h.out low),Ne.symm (h.out bot),either _ _ n₀,either _ _ n₁,either _ _ n₂]
  rw [exclusive_wire] at check
  simp only [wireGlobal,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at check
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ne,a⟩,b⟩,d₀⟩,d₁⟩,d₂⟩,u₀⟩,u₁⟩,u₂⟩ := check
  refine ⟨ne,?_⟩
  funext e
  obtain ⟨x,i⟩ := e
  cases x <;> cases i <;> simp [extend,read,prior,a,b,d₀,d₁,d₂,u₀,u₁,u₂]


theorem send_a : target (add g p) (prior p.a) = bot := by
  change (send g p (prior p.a)).1 = _
  rw [send_prior,if_pos rfl]

theorem send_b : target (add g p) (prior p.b) = top := by
  change (send g p (prior p.b)).1 = _
  rw [send_prior,if_neg (Ne.symm p.ne),if_pos rfl]

theorem other (e : Arc A) (na : e ≠ p.a) (nb : e ≠ p.b) :
    target (add g p) (prior e) = old (target g e) := by
  change (send g p (prior e)).1 = _
  rw [send_prior,if_neg na,if_neg nb]
  rfl

variable {g p} {k : Arc A → Bool}

theorem closed_old {P : Site A → Prop} (cl : Closed (add g p) (extend p k) P) :
    Closed g k (fun v => P (old v)) := by
  intro e he hv
  have arrow : P (target (add g p) (prior e)) := cl (prior e) he hv
  by_cases a : e = p.a
  · subst e
    rw [send_a] at arrow
    exact cl (top,true) he (cl (high,true) he (cl (low,true) he (cl (bot,true) he arrow)))
  by_cases b : e = p.b
  · subst e
    rw [send_b] at arrow
    exact cl (bot,false) he (cl (low,false) he (cl (high,false) he (cl (top,false) he arrow)))
  rw [other _ _ e a b] at arrow
  exact arrow

theorem add_linked (h : Linked g k) (ne : Unequal k p) :
    Linked (add g p) (extend p k) := by
  intro P cl x y hx
  have all : ∀ x y, P (old x) → P (old y) := h _ (closed_old cl)
  have one : k p.a = true ∨ k p.b = true := by
    unfold Unequal at ne
    cases ha : k p.a <;> cases hb : k p.b <;> simp_all
  rcases one with a | b
  · have s : P (old p.a.1) → P bot := by
      intro v
      rw [←send_a g p]
      exact cl (prior p.a) a v
    have l : P bot → P low := cl (bot,true) a
    have m : P low → P high := cl (low,true) a
    have t : P high → P top := cl (high,true) a
    have z : P top → P (old (target g p.a)) := cl (top,true) a
    have v : P (old p.a.1) := by
      cases x with
      | old w => exact all w _ hx
      | top => exact all _ _ (z hx)
      | high => exact all _ _ (z (t hx))
      | low => exact all _ _ (z (t (m hx)))
      | bot => exact all _ _ (z (t (m (l hx))))
    cases y with
    | old w => exact all _ w v
    | bot => exact s v
    | low => exact l (s v)
    | high => exact m (l (s v))
    | top => exact t (m (l (s v)))
  · have s : P (old p.b.1) → P top := by
      intro v
      rw [←send_b g p]
      exact cl (prior p.b) b v
    have l : P top → P high := cl (top,false) b
    have m : P high → P low := cl (high,false) b
    have t : P low → P bot := cl (low,false) b
    have z : P bot → P (old (target g p.b)) := cl (bot,false) b
    have v : P (old p.b.1) := by
      cases x with
      | old w => exact all w _ hx
      | top => exact all _ _ (z (t (m (l hx))))
      | high => exact all _ _ (z (t (m hx)))
      | low => exact all _ _ (z (t hx))
      | bot => exact all _ _ (z hx)
    cases y with
    | old w => exact all _ w v
    | top => exact s v
    | high => exact l (s v)
    | low => exact m (l (s v))
    | bot => exact t (m (l (s v)))

theorem remove_linked (h : Linked (add g p) (extend p k)) (ne : Unequal k p) :
    Linked g k := by
  intro P cl x y hx
  let F : Site A → Prop := fun z => match z with
    | old v => P v
    | _ => if k p.a then P (target g p.a) else P (target g p.b)
  have a (ha : k p.a = true) : F bot ↔ P (target g p.a) := by simp [F,ha]
  have b (hb : k p.b = true) : F bot ↔ P (target g p.b) := by
    have na : k p.a ≠ true := fun h => ne (h.trans hb.symm)
    simp [F,na]
  have closed : Closed (add g p) (extend p k) F := by
    rintro ⟨z,i⟩ he hz
    cases z with
    | old v =>
      let e := (v,i)
      change k e = true at he
      change P e.1 at hz
      change F (target (add g p) (prior e))
      by_cases ha : e = p.a
      · rw [ha,send_a]
        rw [ha] at he hz
        exact (a he).mpr (cl p.a he hz)
      by_cases hb : e = p.b
      · rw [hb,send_b]
        rw [hb] at he hz
        exact (b he).mpr (cl p.b he hz)
      rw [other g p e ha hb]
      exact cl e he hz
    | top =>
      cases i
      · exact hz
      · exact (a he).mp hz
    | high | low => cases i <;> exact hz
    | bot =>
      cases i
      · exact (b he).mp hz
      · exact hz
  exact h F closed (old x) (old y) hx

theorem insert (h : Full g k) (ne : Unequal k p) :
    Full (add g p) (extend p k) :=
  ⟨out_extend p h.out ne,inp_extend g p h.inp ne,add_linked h.linked ne⟩

theorem project {q : Arc (Site A) → Bool} (h : Full (add g p) q) :
    Full g (read q) ∧ Unequal (read q) p := by
  obtain ⟨ne,eq⟩ := local_reverse g p h
  refine ⟨⟨fun v => h.out (old v),?_,?_⟩,ne⟩
  · intro v
    rw [←in_old g p (read q) (v,false),←in_old g p (read q) (v,true),eq]
    exact h.inp (old v)
  · apply remove_linked _ ne
    rw [eq]
    exact h.linked

theorem loopless (h : Loopless g) (p : Pair A) : Loopless (add g p) := by
  rintro ⟨z,i⟩
  cases z with
  | old v =>
    change target (add g p) (prior (v,i)) ≠ old v
    by_cases ha : (v,i) = p.a
    · rw [ha,send_a]; simp
    by_cases hb : (v,i) = p.b
    · rw [hb,send_b]; simp
    rw [other g p _ ha hb]
    exact fun eq => h (v,i) (Site.old.inj eq)
  | _ => cases i <;> intro h <;> cases h

end Wire
end ArcNet

