-- SPDX-License-Identifier: MIT
-- 从实际有限盘的任意短解读出赋值，并确定长度上界 n−2 以内的全部可实现字长。
import LoopQNormal
import LoopQParity
import TableRoute
namespace LoopLock.Audit
open Step Choice Tables Quant Family.Net
set_option maxHeartbeats 900000

variable {n k d : Int} {P A : Board} {w : Word} {cs : SAT.Raw} {q : Nat} {x : Fin q → Bool}

def neutral : Nat → Word
  | 0 => []
  | i+1 => H 0 true :: H 0 false :: neutral i

theorem neutral_run (n : Int) (p : Cell) (i : Nat) : run n p (neutral i)=p := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [neutral,run,run]
    change run n (act n (reverseStep (H 0 true)) (act n (H 0 true) p)) (neutral i)=_
    rw [step_inverse,ih]

theorem neutral_len (i : Nat) : (neutral i).length=2*i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [neutral,List.length_cons,List.length_cons,ih]; omega

theorem neutral_legal (pos : 0<n) (i : Nat) : Legal n (neutral i) := by
  induction i with
  | zero => exact ⟨by simp [validRows,neutral],by simp [neutral]⟩
  | succ i ih =>
    have a : Legal n [H 0 true,H 0 false] := by
      constructor
      · intro j b m
        simp at m
        omega
      · simp
    exact a.append ih

theorem pad (pos : 0<n) (sol : Wins n k A w)
    (ge : k≤d) (parity : d%2=k%2) : ∃ v, Wins n d A v := by
  let t := ((d-k)/2).toNat
  have e : d=k+2*(t:Int) := by
    have u : 0≤(d-k)/2 := by omega
    rw [show (t:Int)=(d-k)/2 from Int.toNat_of_nonneg u]
    omega
  refine ⟨w++neutral t,sol.1.append (neutral_legal pos _),?_,?_⟩
  · intro p hp
    rw [run_append,neutral_run]
    exact sol.2.1 _ hp
  rw [List.length_append,neutral_len]
  have len := sol.2.2
  omega

theorem short_decode (h : SAT.Three cs) (a : Shows cs x A)
    (legal : Legal (sideN cs q) w) (r : Reaches (sideN cs q) A w)
    (few : (w.length:Int)<budgetK cs q+2) :
    (w.length:Int)=budgetK cs q ∧ Hamiltonian (net cs q).vs ((net cs q).edges x) ∧
    Accept cs x := by
  have b := (triple_code q h).perm x
  have sol := (run_iff b a w).mp r
  have v := if_short (sound q h) (base_bound cs q) (ends_apart cs q) legal sol few
  exact ⟨v.1,v.2,(hamilton_iff cs x).mp v.2⟩

theorem wins_parity (h : SAT.Three cs) (a : Shows cs x A)
    (sol : Wins (sideN cs q) d A w) (few : d+1<sideN cs q) :
    d%2=(budgetK cs q)%2 := by
  obtain ⟨leg,r,e⟩ := sol
  have b := (triple_code q h).perm x
  have rb := ((run_iff b a _).mp r).reach b
  have p := forced_parity (sound q h) (base_bound cs q) leg.undo_legal rb
      (by rw [undo_len,e]; exact few)
  rw [undo_len,e] at p
  exact p

theorem spectrum (h : SAT.Three cs) (a : Shows cs x A) (few : d+1<sideN cs q) :
    (∃ w, Wins (sideN cs q) d A w) ↔
      d%2=(budgetK cs q)%2 ∧ (budgetK cs q+2≤d ∨ (d=budgetK cs q ∧ Accept cs x)) := by
  constructor
  · rintro ⟨w,t⟩
    refine ⟨wins_parity h a t few,?_⟩
    by_cases g : budgetK cs q+2≤d
    · exact .inl g
    have e := t.2.2
    have f := short_decode h a t.1 t.2.1 (by omega)
    exact .inr ⟨e.symm.trans f.1,f.2.2⟩
  rintro ⟨p,g|⟨rfl,yes⟩⟩
  · have s : 0<sideN cs q := by
      have t := (bounds q h).1
      unfold sideN; omega
    exact pad s (guaranteed h a) g (by omega)
  obtain ⟨v,l,r⟩ := yes
  exact ⟨_,witness_route h a _ l r⟩

theorem over_one (h : SAT.Three cs) (a : Completion cs q A) :
    ¬ ∃ w, Wins (sideN cs q) (budgetK cs q+1) A w := by
  obtain ⟨_,s⟩ := (available _ h).mp a
  have f : budgetK cs q+1+1<sideN cs q := by
    have t := (bounds q h).2.2.2.2
    unfold budgetK sideN
    omega
  intro e
  have p := ((spectrum h s f).mp e).1
  omega

theorem every (h : SAT.Three cs) (a : Completion cs q A) :
    ∃ x : Fin q → Bool, Shows cs x A ∧ (∀ y : Fin q → Bool, Shows cs y A → y=x) ∧
      (∃ w, Wins (sideN cs q) (budgetK cs q+2) A w) ∧
      (∀ w, Legal (sideN cs q) w → Reaches (sideN cs q) A w →
        (w.length:Int)<budgetK cs q+2 → (w.length:Int)=budgetK cs q ∧ Accept cs x) ∧
      ∀ d : Int, d+1<sideN cs q →
        ((∃ w, Wins (sideN cs q) d A w) ↔
         d%2=(budgetK cs q)%2 ∧ (budgetK cs q+2≤d ∨ (d=budgetK cs q ∧ Accept cs x))) := by
  obtain ⟨x,s⟩ := (available _ h).mp a
  refine ⟨x,s,fun _ t => alone h t s,⟨_,guaranteed h s⟩,?_,fun _ => spectrum h s⟩
  intro v leg r f
  have t := short_decode h s leg r f
  exact ⟨t.1,t.2.2⟩

end LoopLock.Audit
#print axioms LoopLock.Audit.pad
#print axioms LoopLock.Audit.short_decode
#print axioms LoopLock.Audit.spectrum
#print axioms LoopLock.Audit.over_one
#print axioms LoopLock.Audit.every
