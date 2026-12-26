-- SPDX-License-Identifier: MIT
-- 将三次有向图按其 B→A 的结构匹配编号。每条实际弧有独立身份。
-- 选择的约束仅是每点恰一入、恰一出和全图可达。以下从头证明匹配弧必选。
import TRVBNet
namespace DirectedTRVB
open Marked
namespace Cubic
variable {W : Type}

abbrev Point (W : Type) := V W × Bool

inductive Link (W : Type) where
  | rigid (x : V W)
  | free (e : Edge W)
  deriving DecidableEq

open Link
def src : Link W → Point W
  | rigid x => (x,false)
  | free e => (e.1,true)

def dst (d : Digraph W) : Link W → Point W
  | rigid x => (x,true)
  | free e => (d.target e,false)

def UniqueAt (p : Link W → Bool) (endpt : Link W → Point W) : Prop :=
  ∀ v, ∃ a, endpt a = v ∧ p a = true ∧
    ∀ b, endpt b = v → p b = true → b = a

def follows (d : Digraph W) (p : Link W → Bool) (x y : Point W) : Prop :=
  ∃ a, src a = x ∧ p a = true ∧ dst d a = y

def Hamilton (d : Digraph W) (p : Link W → Bool) : Prop :=
  UniqueAt p src ∧ UniqueAt p (dst d) ∧ AllReach (follows d p)

def project (p : Link W → Bool) (x : Edge W) : Bool := p (free x)

def insert (k : Edge W → Bool) : Link W → Bool
  | rigid _ => true
  | free x => k x

variable {d : Digraph W} {p : Link W → Bool} {k : Edge W → Bool}

theorem forced (h : UniqueAt p src) (x : V W) : p (rigid x) = true := by
  obtain ⟨a,ha,pa,_⟩ := h (x,false)
  cases a with
  | free => simp [src] at ha
  | rigid v =>
    have e : v = x := congrArg Prod.fst ha
    exact e ▸ pa

theorem restored (h : UniqueAt p src) : insert (project p) = p := by
  funext a
  cases a with
  | free => rfl
  | rigid x => exact (forced h x).symm

theorem unique_pair {t : Link W → Point W} (h : UniqueAt p t) (v : Point W)
    (a : Bool → Link W) (lh : ∀ i, t (a i) = v)
    (all : ∀ e, t e = v → ∃ i, a i = e) (ne : a false ≠ a true) :
    p (a false) ≠ p (a true) := by
  obtain ⟨e,he,pe,only⟩ := h v
  obtain ⟨i,rfl⟩ := all _ he
  intro eq
  cases i
  · exact ne (only (a true) (lh _) (eq.symm.trans pe)).symm
  · exact ne (only (a false) (lh _) (eq.trans pe))

theorem out_iff (e : Link W) (v : V W) :
    src e = (v,true) ↔ ∃ i, free (v,i) = e := by
  cases e with
  | rigid x => simp [src]
  | free x =>
    obtain ⟨u,i⟩ := x
    simp [src,eq_comm]

theorem in_iff (d : Digraph W) (e : Link W) (v : V W) :
    dst d e = (v,false) ↔ ∃ i, free (d.entering v i) = e := by
  constructor
  · intro h
    cases e with
    | rigid => simp [dst] at h
    | free x =>
      have eq : d.target x = v := congrArg Prod.fst h
      subst v
      exact ⟨d.slot x,congrArg free (d.back x)⟩
  · rintro ⟨i,rfl⟩
    simp [dst,d.correct]

theorem local_out (h : UniqueAt p src) : Out (project p) := by
  intro v
  exact unique_pair h (v,true) (fun i => free (v,i)) (fun _ => rfl)
    (fun e => (out_iff e v).mp) (by simp)

theorem local_in (h : UniqueAt p (dst d)) : Inp d.toData (project p) := by
  intro v
  exact unique_pair h (v,false) (fun i => free (d.entering v i)) (by simp [dst,d.correct])
    (fun e => (in_iff d e v).mp)
    (fun eq => Bool.noConfusion (port_inj (s := false) (v := v) (i := false)
      (j := true) d (free.inj eq)))

theorem lift_step (out : UniqueAt p src) :
    follows d p = Step (lift (Marked.next d.toData (project p))) := by
  funext x y
  apply propext
  constructor
  · rintro ⟨a,rfl,ha,rfl⟩
    cases a with
    | rigid => rfl
    | free e =>
      change (d.target (chosen (project p) e.1),false) = (d.target e,false)
      rw [chosen_of_true (e := e) (local_out out) ha]
  · intro h
    change lift _ x = y at h
    subst y
    rcases x with ⟨v,_|_⟩
    · exact ⟨rigid v,rfl,forced out v,rfl⟩
    · exact ⟨free (chosen (project p) v),rfl,chosen_true (local_out out) v,rfl⟩

theorem compress (h : Hamilton d p) : Orbit d (project p) := by
  obtain ⟨ho,hi,walk⟩ := h
  rw [lift_step ho,matched_contraction] at walk
  exact ⟨local_out ho,local_in hi,walk⟩

theorem pair_at {t : Link W → Point W} (p : Link W → Bool) (v : Point W)
    (a : Bool → Link W) (lh : ∀ i, t (a i) = v)
    (all : ∀ e, t e = v → ∃ i, a i = e) (ne : p (a false) ≠ p (a true)) :
    ∃ e, t e = v ∧ p e = true ∧ ∀ b, t b = v → p b = true → b = e := by
  cases h : p (a false)
  · have pe : p (a true) = true := by
      cases ht : p (a true)
      · exact False.elim (ne (h.trans ht.symm))
      · rfl
    refine ⟨a true,lh _,pe,?_⟩
    intro b hb pb
    obtain ⟨i,rfl⟩ := all b hb
    cases i
    · exact False.elim (Bool.noConfusion (h.symm.trans pb))
    · rfl
  · refine ⟨a false,lh _,h,?_⟩
    intro b hb pb
    obtain ⟨i,rfl⟩ := all b hb
    cases i
    · rfl
    · exact False.elim (ne (h.trans pb.symm))

theorem insert_out (ho : Out k) : UniqueAt (insert k) src := by
  rintro ⟨v,_|_⟩
  · refine ⟨rigid v,rfl,rfl,?_⟩
    intro b hb _
    cases b with
    | free => simp [src] at hb
    | rigid => exact congrArg rigid (congrArg Prod.fst hb)
  · exact pair_at (insert k) (v,true) (fun i => free (v,i))
      (fun _ => rfl) (fun e => (out_iff e v).mp) (ho v)

theorem insert_in (hi : Inp d.toData k) : UniqueAt (insert k) (dst d) := by
  rintro ⟨v,_|_⟩
  · exact pair_at (insert k) (v,false) (fun i => free (d.entering v i))
      (by simp [dst,d.correct]) (fun e => (in_iff d e v).mp) (hi v)
  · refine ⟨rigid v,rfl,rfl,?_⟩
    intro b hb _
    cases b with
    | free => simp [dst] at hb
    | rigid => exact congrArg rigid (congrArg Prod.fst hb)

theorem restore (h : Orbit d k) : Hamilton d (insert k) := by
  refine ⟨insert_out h.1,insert_in h.2.1,?_⟩
  rw [lift_step (insert_out h.1),matched_contraction]
  exact h.2.2

theorem exact_chain (p : Link W → Bool) :
    Hamilton d p ↔ (∀ v, p (rigid v) = true) ∧ Orbit d (project p) := by
  constructor
  · intro h
    exact ⟨forced h.1,compress h⟩
  · rintro ⟨h,orbit⟩
    have eq : insert (project p) = p := by
      funext a
      cases a with
      | rigid v => exact (h v).symm
      | free => rfl
    exact eq ▸ restore orbit

end Cubic
end DirectedTRVB

