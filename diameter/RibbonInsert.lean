-- SPDX-License-Identifier: MIT
-- 在同一弧的任意位置装入一根四线带。左边留在原入口，右边沿新出口继续。
-- 两个端都如此处理，因而不假定一条弧只出现一次。
import RibbonNames
namespace Weave
open ArcNet Wire Site Marked
variable {X C A : Type} [DecidableEq A] {d : Spec X C}
  {f : Network A} {s : Places X C A} {l r : List (Item A C)} {x : Item A C}

def later (p : Pair A) (e : Arc A) : Arc (Site A) :=
  if e = p.a then (top,true) else if e = p.b then (bot,false) else prior e

theorem later_inj (p : Pair A) : Injective (later p) := by
  intro u v h
  unfold later at h
  by_cases ua : u = p.a <;> by_cases ub : u = p.b <;>
    by_cases va : v = p.a <;> by_cases vb : v = p.b <;>
    simp [ua,ub,va,vb,p.ne,Ne.symm p.ne] at h <;>
    first | exact prior_inj h | exact ua.trans va.symm | exact ub.trans vb.symm | cases h

theorem later_trace (p : Pair A) (e : Arc A) : Trace p e (later p e) := by
  unfold later
  split
  · subst e; exact .afterA
  split
  · subst e; exact .afterB
  exact .first _

def remains (l : List (Item A C)) (x : Item A C) (r : List (Item A C)) :=
  goods prior prior_inj l ++ goods (later x.p) (later_inj x.p) r

theorem retains (l : List (Item A C)) (x : Item A C) (r : List (Item A C)) :
    Routed x.p (pairs l ++ pairs r) (pairs (remains l x r)) := by
  have t (ys : List (Item A C)) (m : Arc A → Arc (Site A)) (inj : Injective m)
      (tr : ∀ e, Trace x.p e (m e)) :
      Routed x.p (pairs ys) (pairs (goods m inj ys)) := by
    constructor
    · intro p hp
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
      exact ⟨_,List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨v,hv,rfl⟩,rfl⟩,tr _,tr _⟩
    · intro q hq
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hq
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
      exact ⟨_,List.mem_map.mpr ⟨_,hu,rfl⟩,tr _,tr _⟩
  have u := t l prior prior_inj Trace.first
  have v := t r (later x.p) (later_inj x.p) (later_trace x.p)
  rw [remains,pairs_join]
  constructor
  · intro p hp
    rcases DirectedTRVB.mem_plus.mp hp with h|h
    · obtain ⟨q,a,b⟩ := u.1 p h; exact ⟨q,DirectedTRVB.mem_plus.mpr (Or.inl a),b⟩
    · obtain ⟨q,a,b⟩ := v.1 p h; exact ⟨q,DirectedTRVB.mem_plus.mpr (Or.inr a),b⟩
  · intro q hq
    rcases DirectedTRVB.mem_plus.mp hq with h|h
    · obtain ⟨p,a,b⟩ := u.2 q h; exact ⟨p,DirectedTRVB.mem_plus.mpr (Or.inl a),b⟩
    · obtain ⟨p,a,b⟩ := v.2 q h; exact ⟨p,DirectedTRVB.mem_plus.mpr (Or.inr a),b⟩

def inserted (s : Places X C A) (w : Band C) : Places X C (Site A) where
  src
    | old u => s.src u
    | top => .cap w.1 true true
    | high => .cap w.2 false false
    | low => .cap w.1 true false
    | bot => .cap w.2 false true
  dst
    | old u => s.dst u
    | top => .cap w.2 false false
    | high => .cap w.1 true true
    | low => .cap w.2 false true
    | bot => .cap w.1 true false

theorem rem_insert {φ : Bosboom.Node X C → A} (w : Band C) (h : Remembers s φ) :
    Remembers (inserted s w) (fun v => old (φ v)) := by
  intro y v
  cases y <;> simp [inserted] <;> exact h _ _

theorem first_empty (p : Pair A) (e : Arc A) (r : List (Item A C))
    (h : e = p.a ∨ e = p.b) :
    queue (prior e) (goods (later p) (later_inj p) r) = [] := by
  apply queue_off
  intro u eq
  unfold later at eq
  split at eq
  · cases eq
  split at eq
  · cases eq
  have := prior_inj eq
  subst u
  exact h.elim (by assumption) (by assumption)

theorem free_empty (e : Arc (Site A)) (l r : List (Item A C))
    (x : Item A C) (a : ∀ u, e ≠ prior u) (b : e ≠ (top,true)) (c : e ≠ (bot,false)) :
    queue e (remains l x r) = [] := by
  rw [remains,queue_join,queue_off _ _ _ a,queue_off]
  · rfl
  intro u
  unfold later
  split
  · exact b
  split
  · exact c
  exact a u

theorem trail_left (h : Slots d f s (l ++ x::r)) :
    Trail d (mapArc s.src x.p.a) (queue x.p.a l) (lead (x.key.1,true)) ∧
    Trail d (ender (x.key.1,true)) (queue x.p.a r) (mapArc s.dst (f.send x.p.a)) := by
  apply splice.mp
  have w := h x.p.a
  rw [queue_join,queue,show inlets x.p.a x = [(x.key.1,true)] by simp [inlets]] at w
  exact w

theorem trail_right (h : Slots d f s (l ++ x::r)) :
    Trail d (mapArc s.src x.p.b) (queue x.p.b l) (lead (x.key.2,false)) ∧
    Trail d (ender (x.key.2,false)) (queue x.p.b r) (mapArc s.dst (f.send x.p.b)) := by
  apply splice.mp
  have w := h x.p.b
  rw [queue_join,queue,show inlets x.p.b x = [(x.key.2,false)] by
    simp [inlets,Ne.symm x.p.ne]] at w
  exact w

theorem insert_old (h : Slots d f s (l ++ x::r)) (e : Arc A) :
    Trail d (mapArc (inserted s x.key).src (prior e)) (queue (prior e) (remains l x r))
      (mapArc (inserted s x.key).dst (Wire.send f x.p (prior e))) := by
  rw [remains,queue_join,queue_move,send_prior]
  split
  · subst e
    rw [first_empty _ _ _ (Or.inl rfl),List.append_nil]
    exact (trail_left h).1
  split
  · subst e
    rw [first_empty _ _ _ (Or.inr rfl),List.append_nil]
    exact (trail_right h).1
  rename_i ha hb
  have eq : later x.p e = prior e := by simp [later,ha,hb]
  have q := queue_move (later x.p) (later_inj x.p) e r
  rw [eq] at q
  rw [q]
  have u := h e
  rw [queue_join,queue,show inlets e x = [] by simp [inlets,ha,hb],List.nil_append] at u
  exact u

theorem insert_slots (h : Slots d f s (l ++ x::r)) :
    Slots d (Wire.add f x.p) (inserted s x.key) (remains l x r) := by
  rintro ⟨v,i⟩
  cases v
  case old u => exact insert_old h (u,i)
  case' top =>
    cases i
    case true =>
      have q := queue_move (later x.p) (later_inj x.p) x.p.a r
      rw [show later x.p x.p.a = (top,true) by simp [later]] at q
      rw [remains,queue_join,queue_off _ _ _ (by intro _ h; cases h),q,List.nil_append]
      exact (trail_left h).2
  case' bot =>
    cases i
    case false =>
      have q := queue_move (later x.p) (later_inj x.p) x.p.b r
      rw [show later x.p x.p.b = (bot,false) by simp [later,Ne.symm x.p.ne]] at q
      rw [remains,queue_join,queue_off _ _ _ (by intro _ h; cases h),q,List.nil_append]
      exact (trail_right h).2
  case' high => cases i
  case' low => cases i
  all_goals
    rw [free_empty _ l r x (by intro _ h; cases h) (by intro h; cases h) (by intro h; cases h)]
    rfl
end Weave
#print axioms Weave.insert_slots


