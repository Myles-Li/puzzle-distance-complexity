-- SPDX-License-Identifier: MIT
-- 每个小盘至少有一块牌增距。达到计数下界时所有这些牌互异且没有其余增距步。
import SnakeRotor
namespace MDStair.Snake
open ClearRows Parking OptimalSearch Belt.Reversed MDPad
set_option maxHeartbeats 900000
variable {I J : Type}

theorem extract {y : J} {l : List J} (m : y∈l) :
    ∃ t : List J, t.length+1=l.length ∧ (∀ j, j∈l ↔ j=y ∨ j∈t) ∧
      (Distinct t → y∉t → Distinct l) := by
  induction l with
  | nil => contradiction
  | cons i l ih =>
    by_cases e : i=y
    · subst i
      exact ⟨l,rfl,fun j => List.mem_cons,fun a b => ⟨b,a⟩⟩
    obtain ⟨t,d,rel,k⟩ := ih ((List.mem_cons.mp m).resolve_left (Ne.symm e))
    refine ⟨i::t,?_,?_,?_⟩
    · rw [List.length_cons,List.length_cons]; omega
    · intro j
      rw [List.mem_cons,List.mem_cons,rel]
      exact ⟨fun h => h.elim (fun a => .inr (.inl a))
        (fun b => b.elim .inl (fun c => .inr (.inr c))),
        fun h => h.elim (fun a => .inr (.inl a))
        (fun b => b.elim .inl (fun c => .inr (.inr c)))⟩
    intro a b
    exact ⟨fun h => (rel i).mp h |>.elim e a.1,k a.2 (fun z => b (List.mem_cons_of_mem _ z))⟩

theorem pay (f : I → J → Prop) (sep : ∀ i j y, f i y → f j y → i=j)
    (l : List I) (d : Distinct l) (r : List J)
    (asked : ∀ i, i∈l → ∃ j, j∈r ∧ f i j) :
    l.length≤r.length ∧
      (r.length≤l.length → Distinct r ∧ ∀ y, y∈r → ∃ i, i∈l ∧ f i y) := by
  induction l generalizing r with
  | nil =>
    refine ⟨Nat.zero_le _,?_⟩
    cases r with
    | nil => exact fun _ => ⟨trivial,fun _ e => by contradiction⟩
    | cons i l => simp
  | cons i l ih =>
    obtain ⟨y,m,h⟩ := asked i (List.Mem.head _)
    obtain ⟨t,len,link,lift⟩ := extract m
    obtain ⟨a,b⟩ := ih d.2 t (by
      intro j e
      obtain ⟨z,q,p⟩ := asked j (List.mem_cons_of_mem _ e)
      have ne : z≠y := by
        intro eq
        subst z
        have eq := sep i j y h p
        exact d.1 (eq ▸ e)
      exact ⟨z,((link z).mp q).resolve_left ne,p⟩)
    rw [List.length_cons,←len]
    refine ⟨by omega,?_⟩
    intro small
    obtain ⟨dt,hit⟩ := b (by omega)
    constructor
    · apply lift dt
      intro q
      obtain ⟨j,e,p⟩ := hit y q
      have eq := sep i j y h p
      exact d.1 (eq ▸ e)
    intro z e
    rcases (link z).mp e with rfl|q
    · exact ⟨i,List.Mem.head _,h⟩
    obtain ⟨j,m,p⟩ := hit z q
    exact ⟨j,List.mem_cons_of_mem _ m,p⟩
#print axioms pay

variable {n N t s : Nat} {X : Normal n} {l : List (Number N)}
  {R : Ring (sizes n t) N 1}
abbrev zero (t : Nat) : Fin (t+1) := ⟨0,Nat.succ_pos _⟩

def group (X : Normal n) (t : Nat) : Puzzles (sizes n t) :=
  fun i => Fin.cases (motive:=fun i => Normal (sizes n t i)) X (fun _ => Rotor.rotor) i

theorem legal (f : OptimalSearch.Sliding.Hard.Filled n X) (x : X.2=corner n)
    (u : ∀ i, Geo.weight (rowGoal n) X i≤2) : Legal (group X t) := by
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => exact f
    | succ => exact Rotor.full
  · intro i
    cases i using Fin.cases with
    | zero => exact x
    | succ => exact Rotor.blank
  intro i
  cases i using Fin.cases with
  | zero => exact u
  | succ => exact Rotor.short

theorem account (ok : Legal (group X t)) (p : Log (R.board (group X t)) s (rowGoal N) l) :
    t≤l.length ∧ (l.length≤t → Walk (RealEdge n) X (Geo.score n X) (rowGoal n)) := by
  have painted := (Ring.printed R.bare ok (Belt.index_fresh _)).1
  let f : Fin t → Number N → Prop :=
    fun i j => Core (sizes n t i.succ) (R.o i.succ) (cell N j)
  have sep : ∀ i j y, f i y → f j y → i=j := by
    intro i j y a b
    exact Fin.succ_inj.mp (R.extent (i:=i.succ) (j:=j.succ) a.1 b.1)
  have claim : ∀ i, i∈Belt.indices t → ∃ j, j∈l ∧ f i j := by
    intro i m
    have ins : i.succ∈Belt.indices (t+1) := by
      rw [Belt.indices]
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,m,rfl⟩)
    exact Window.charge (W:=R.win i.succ) (X:=Rotor.rotor) Rotor.full Rotor.blank
      Rotor.locked Rotor.moved (painted.done i.succ ins) p
  have h := pay f sep _ (Belt.index_fresh t) l claim
  rw [size_indices] at h
  refine ⟨h.1,?_⟩
  intro few
  obtain ⟨fresh,all⟩ := h.2 few
  have m : zero t∈Belt.indices (t+1) := by rw [Belt.indices]; exact List.Mem.head _
  have safe : (R.win (zero t)).Quiet 1 l := by
    intro j mem close
    obtain ⟨i,_,a⟩ := all j mem
    have eq := R.sep (zero t) i.succ (cell N j) close (to_near _ a.1)
    have bad := congrArg Fin.val eq
    contradiction
  exact Window.recover_limited (ok.full (zero t)) (ok.blank (zero t)) (painted.set m)
    painted.short p (Window.Limited.once fresh) safe

#print axioms account
end MDStair.Snake

