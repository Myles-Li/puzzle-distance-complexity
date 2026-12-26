-- SPDX-License-Identifier: MIT
import LoopMoveSign

/-!
所有表共同拥有某一长度奇偶性的解，便足以推出置换同号。
长度只在预算值和预算值加二中取值是其中一例。
-/
namespace LoopLock.Odd
open Choice
variable {n : Int} {P Q U V T : Board}

def parityAt (n : Int) (k : Nat) :=
  if k%2=0 then false else bit n [.H 0 true]

theorem word_length (pos : 0<n) (w : Word) : bit n w=parityAt n w.length := by
  induction w with
  | nil => exact empty n
  | cons s w ih =>
    rw [bit_cons pos,uniform_step pos s,ih,List.length_cons]
    by_cases e : w.length%2=0
    · have d : (w.length+1)%2≠0 := by omega
      rw [parityAt,parityAt,if_pos e,if_neg d]
      cases bit n [.H 0 true] <;> rfl
    have d : (w.length+1)%2=0 := by omega
    rw [parityAt,parityAt,if_neg e,if_pos d]
    cases bit n [.H 0 true] <;> rfl

theorem by_word (pos : 0<n) {w : Word}
    (u : Table n P U) (r : Reaches n P w) :
    parity n U=parityAt n w.length := by
  rw [parity,←make_eq (reverse_table pos r u)]
  exact (word_length pos (undo w)).trans (congrArg (parityAt n) (undo_len w))

theorem by_solution (pos : 0<n) {w : Word}
    (u : Table n P U) (p : BoardPerm n P) (r : Solves n P w) :
    parity n U=parityAt n w.length := by
  rw [by_word pos u (r.reach p),undo_len]

def HasParity (n : Int) (k : Nat) (T : Board) :=
  ∃ P w, BoardPerm n P ∧ Table n P T ∧ Solves n P w ∧ w.length%2=k%2

def TwoLengths (n : Int) (k : Nat) (T : Board) :=
  ∃ P w, BoardPerm n P ∧ Table n P T ∧ Solves n P w ∧
    (w.length=k ∨ w.length=k+2)

theorem common_sign (pos : 0<n) {k : Nat} (h : HasParity n k T) :
    parity n T=parityAt n k := by
  obtain ⟨P,w,p,t,r,len⟩ := h
  rw [by_solution pos t p r]
  unfold parityAt
  rw [len]

theorem two_sign (pos : 0<n) {k : Nat} (h : TwoLengths n k T) :
    parity n T=parityAt n k := by
  obtain ⟨P,w,p,t,r,len⟩ := h
  exact common_sign pos ⟨P,w,p,t,r,by omega⟩

#print axioms word_length
#print axioms by_solution
#print axioms common_sign
#print axioms two_sign

end LoopLock.Odd
