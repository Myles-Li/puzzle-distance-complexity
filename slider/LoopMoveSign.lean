-- SPDX-License-Identifier: MIT
import LoopOddSharp

/-!
对任意边长，所有一步操作由交换坐标、平移与反射互相共轭。
因而长度奇偶相同的操作字产生同号置换，无须预设奇数阶。
-/
namespace LoopLock.Odd
open SlideCore.Finishing Choice
variable {n : Int} {P Q F : Board}

theorem conjugate (p : BoardPerm n P) (q : BoardPerm n Q) (f : BoardPerm n F)
    (comm : Agrees n (F ∘ P) (Q ∘ F)) : parity n P=parity n Q := by
  have eq := extend_agree comm
  rw [extend_comp _ p,extend_comp _ f] at eq
  have z := congrArg (sign (region n)) eq
  rw [compose (extended_inj f) (extended_inj p) (supported _ _) (supported _ _),
      compose (extended_inj q) (extended_inj f) (supported _ _) (supported _ _)] at z
  have cancel (a b c : Bool) (h : Bool.xor a b=Bool.xor c a) : b=c := by
    cases a <;> cases b <;> cases c <;> trivial
  exact cancel _ _ _ z

theorem involution (valid : ∀ p, inside n p → inside n (F p))
    (back : ∀ p, inside n p → F (F p)=p) : BoardPerm n F := by
  refine ⟨valid,?_,fun p hp => ⟨F p,valid _ hp,back _ hp⟩⟩
  intro p q a b e
  exact (back _ a).symm.trans ((congrArg F e).trans (back _ b))

def transpose : Board := fun p => (p.2,p.1)

theorem transpose_perm (n : Int) : BoardPerm n transpose :=
  involution (fun _ h => ⟨h.2,h.1⟩) (fun _ _ => rfl)

theorem vertical (pos : 0<n) (r : Int) (b : Bool) :
    bit n [.V r b]=bit n [.H r b] := by
  apply conjugate (make_perm pos _) (make_perm pos _) (transpose_perm n)
  intro p _
  simp [make,transpose,run,canon,act]

def orient (b : Bool) (j : Int) : Int := if b then j else 0-j
def flip (n r : Int) (b : Bool) : Board :=
  fun p => canon n (r-p.1,orient b p.2)

theorem sub_mod (n r x : Int) : (r-x%n)%n=(r-x)%n := by
  rw [Int.sub_emod r (x%n),Int.emod_emod,←Int.sub_emod]

theorem flip_norm (n r : Int) (b : Bool) (p : Cell) :
    flip n r b (canon n p)=flip n r b p := by
  cases b <;> simp [flip,canon,orient,sub_mod,Int.emod_emod]
  simpa using sub_mod n 0 p.2

theorem flip_perm (pos : 0<n) (r : Int) (b : Bool) : BoardPerm n (flip n r b) := by
  refine involution (fun p _ => canon_inside pos _) ?_
  intro p hp
  rw [show flip n r b p=canon n (r-p.1,orient b p.2) by rfl,flip_norm]
  refine Eq.trans ?_ (canon_eq hp)
  have e : orient b (orient b p.2)=p.2 := by cases b <;> simp [orient]
  simp [flip,e,show r-(r-p.1)=p.1 by omega]

theorem centered (n r i : Int) : (r-i)%n=0%n ↔ i%n=r%n := by
  constructor
  · intro e
    have a := add_congr e i
    simp at a
    exact a.symm
  intro e
  rw [Int.sub_emod,e,Int.sub_self]

theorem move_to_origin (n r : Int) (b : Bool) (p : Cell) :
    flip n r b (act n (.H r b) p) =
      canon n (act n (.H 0 true) (r-p.1,orient b p.2)) := by
  have cond := centered n r p.1
  have jump : orient b (p.2+unit b)=orient b p.2+unit true := by
    cases b <;> simp [unit,orient] <;> omega
  by_cases pos : p.1%n=r%n
  · simp only [flip,act,if_pos pos,if_pos (cond.mpr pos),jump]
  simp only [flip,act,if_neg pos,if_neg (fun e => pos (cond.mp e))]

theorem horizontal (pos : 0<n) (r : Int) (b : Bool) :
    bit n [.H r b]=bit n [.H 0 true] := by
  apply conjugate (make_perm pos _) (make_perm pos _) (flip_perm pos r b)
  intro p _
  change flip n r b (canon n (act n (.H r b) p))=
    canon n (act n (.H 0 true) (flip n r b p))
  rw [flip_norm,move_to_origin]
  exact (run_canon n (r-p.1,orient b p.2) [.H 0 true]).symm

theorem uniform_step (pos : 0<n) (s : Step) : bit n [s]=bit n [.H 0 true] := by
  cases s with
  | H r b => exact horizontal pos r b
  | V r b => exact (vertical pos r b).trans (horizontal pos r b)

#print axioms conjugate
#print axioms vertical
#print axioms horizontal
#print axioms uniform_step

end LoopLock.Odd
